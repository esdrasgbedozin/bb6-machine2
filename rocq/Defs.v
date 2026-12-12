(* Machine 2 : 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC  (holdout BB(6)).
   Definitions communes : machine, codage des rubans au retour au mur, relation de passage [pas].

   Configuration au retour au mur (marque k0 = 1, queue de longueur c + 3j) :
     W {{A}}> 0 1111 [blocs Ls] 0 1^(c+3j) 0 0 0 ...
   Les trois decalages de queue : c = 6 (r = 0), c = 7 (r = 1), c = 2 (r = -4).
   ou chaque bloc de valeur x est  0 1^(3x)  (x = 0 : bloc vide, reduit a un seul 0).
   Le mur W (longue suite de 1) n'est jamais lu : il est universellement quantifie. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.

Definition tm := Eval compute in (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Notation "c -->* c'" := (c -[tm]->* c') (at level 40).
Notation "c -->+ c'" := (c -[tm]->+ c') (at level 40).

(* ---------- Codage des listes de chiffres ---------- *)

(* Bloc de valeur x : un 0 puis 3x uns. *)
Definition blk (x : nat) : list Sym := [0] ++ [1]^^(3 * x).
Fixpoint blocks (Ls : list nat) : list Sym :=
  match Ls with [] => [] | x :: Ls => blk x ++ blocks Ls end.

(* Chiffres tous >= 1 (aucun bloc vide). *)
Definition nz (Ls : list nat) : Prop := Forall (fun x => 1%nat <= x) Ls.

(* Pile gauche apres balayage droit d'une liste de blocs non vides : un bloc de valeur v devient
   1 (110)^v, lu du mur vers la tete. (l <* xs = xs ++ l : le premier element de xs est la case la
   plus proche de la tete.) *)
Fixpoint rstack (Ls : list nat) (l : side) : side :=
  match Ls with [] => l | v :: Ls => rstack Ls (l <* [1] <* [0;1;1]^^v) end.

(* Bloc compresse de valeur b + 1, regroupe avec le 0 qui le precede (lu de la tete vers le mur) :
   [1;1] ++ [0;1;1]^^b ++ [1;0]. *)
Definition cblk (b : nat) : list Sym := [1;1] ++ [0;1;1]^^b ++ [1;0].
Fixpoint cstack (Ls : list nat) (l : side) : side :=
  match Ls with
  | [] => l
  | O :: Ls => cstack Ls l            (* cas jamais atteint (hypothese nz) *)
  | S b :: Ls => cstack Ls (l <* cblk b)
  end.

(* Queue Tj de decalage c (longueur c + 3j), suivie de zeros a l'infini. *)
Definition queue (c j : nat) : side := [0] *> [1]^^(c + 3 * j) *> const 0.

(* Les trois decalages observes : c = 6 (r = 0), c = 7 (r = 1), c = 2 (r = -4). *)
Definition offset (c : nat) : Prop := c = 6 \/ c = 7 \/ c = 2.

(* Configuration au retour au mur (marque 1), et configuration "resultat" (le mur a grandi de 3,
   la tete vient d'arriver sur le 0 qui suit le mur) : les deux coincident, voir [retour_eq]. *)
Definition retour (W : side) (c : nat) (Ls : list nat) (j : nat) : Q * tape :=
  W {{A}}> [0;1;1;1;1] *> blocks Ls *> queue c j.

(* ---------- La relation de passage (regles A, B generale, C) ---------- *)

(* Apres le demi-tour sur un bloc vide, la machine repart vers la droite sur la sous-liste X avec
   la queue : le premier chiffre de X (ou j si X est vide) est augmente de 1. *)
Definition bump (X : list nat) (j : nat) : list nat * nat :=
  match X with [] => ([], S j) | b :: Y => (S b :: Y, j) end.

Inductive pas : list nat -> nat -> list nat -> nat -> Prop :=
  (* A : aucun bloc vide.  Ls Tj -> Ls j T0  (j = 0 donne le bloc vide). *)
| pas_A : forall Ls j, nz Ls -> pas Ls j (Ls ++ [j]) 0
  (* B generale : premier bloc vide precede de n = m + 2 >= 2.
     P n 0 X Tj -> P (n-2) 1 pas(X+)  ou X+ = bump X j. *)
| pas_B : forall P m X j X' j',
    nz P ->
    pas (fst (bump X j)) (snd (bump X j)) X' j' ->
    pas (P ++ S (S m) :: O :: X) j (P ++ m :: 1%nat :: X') j'
  (* C, fin de liste : P a 1 0 Tj -> P T(a+1+j)  (a >= 1 ; j = 0 dans le moule). *)
| pas_C0 : forall P a j, nz P ->
    pas (P ++ [S a; 1%nat; O]) j P (S a + 1 + j)
  (* C, suite : P a 1 0 b Y -> P (a+1+b) Y  (a, b >= 1 ; b = 1 dans le moule). *)
| pas_C1 : forall P a b Y j, nz P ->
    pas (P ++ S a :: 1%nat :: O :: S b :: Y) j (P ++ (S a + 1 + S b) :: Y) j.

(* ---------- Lemmes elementaires sur le codage ---------- *)

Lemma blocks_app L1 L2 : blocks (L1 ++ L2) = blocks L1 ++ blocks L2.
Proof. induction L1 as [|x L1 IH]; cbn; [reflexivity | rewrite IH, app_assoc; reflexivity]. Qed.

Lemma blocks_cons x Ls r : blocks (x :: Ls) *> r = [0] *> [1]^^(3 * x) *> blocks Ls *> r.
Proof. cbn [blocks blk]. repeat rewrite Str_app_assoc. reflexivity. Qed.

Lemma blocks_app_r L1 L2 r : blocks (L1 ++ L2) *> r = blocks L1 *> blocks L2 *> r.
Proof. rewrite blocks_app, Str_app_assoc. reflexivity. Qed.

Lemma nz_app L1 L2 : nz (L1 ++ L2) <-> nz L1 /\ nz L2.
Proof. apply Forall_app. Qed.

Lemma nz_cons x Ls : nz (x :: Ls) <-> 1%nat <= x /\ nz Ls.
Proof. split; intros H; [inversion H; auto | constructor; tauto]. Qed.

(* Deux ecritures de la meme configuration : tete sur le 0 au sommet de la pile gauche. *)
Lemma retour_eq W c Ls j :
  W <* [0;1;1;1] <{{A}} [1;1;1;1] *> blocks Ls *> queue c j = retour (W <* [1;1;1]) c Ls j.
Proof. reflexivity. Qed.

Lemma z4 : [0;0;0;0] *> const 0 = const 0.
Proof. cbn. repeat rewrite <- const_unfold. reflexivity. Qed.

Lemma queue_z c j : queue c j = [0] *> [1]^^(c + 3 * j) *> [0;0;0;0] *> const 0.
Proof. unfold queue. rewrite z4. reflexivity. Qed.

Lemma offset_pos c : offset c -> exists c', c = S c'.
Proof. intros [E | [E | E]]; subst; eexists; reflexivity. Qed.

(* ---------- Queue avec contexte droit explicite (anticipation de l'etape 2) ----------
   qz c j n R : la queue 0 1^(c+3j), puis n zeros, puis un contexte R quelconque. Un passage ne lit
   que quatre de ces zeros, et en consomme quatre (regle A) ou aucun (regles B, C).
   queue c j est le cas n = 4, R = const 0 (lemme qz_const). *)
Definition qz (c j n : nat) (R : side) : side := [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R.

Lemma qz_const c j : qz c j 4 (const 0) = queue c j.
Proof. unfold qz. rewrite queue_z. reflexivity. Qed.

Lemma qz_4 c j n R : 4 <= n -> qz c j n R = [0] *> [1]^^(c + 3 * j) *> [0;0;0;0] *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. unfold qz. f_equal. f_equal.
  assert (E : n = 4 + (n - 4)) by lia. rewrite E at 1. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.

(* Retour au mur avec contexte droit explicite. *)
Definition retour_g (W : side) (c : nat) (Ls : list nat) (j n : nat) (R : side) : Q * tape :=
  W {{A}}> [0;1;1;1;1] *> blocks Ls *> qz c j n R.

Lemma retour_g_const W c Ls j : retour_g W c Ls j 4 (const 0) = retour W c Ls j.
Proof. unfold retour_g, retour. rewrite qz_const. reflexivity. Qed.

Lemma retour_g_eq W c Ls j n R :
  W <* [0;1;1;1] <{{A}} [1;1;1;1] *> blocks Ls *> qz c j n R = retour_g (W <* [1;1;1]) c Ls j n R.
Proof. reflexivity. Qed.

(* Des zeros devant const 0 ne changent rien : qz avec le contexte const 0 est queue, quel que soit n. *)
Lemma zeros_const n : [0]^^n *> const 0 = const 0.
Proof. induction n as [|n IH]; [reflexivity |]. cbn [lpow]. rewrite Str_app_assoc, IH. cbn. rewrite <- const_unfold. reflexivity. Qed.

Lemma qz_const_any c j n : qz c j n (const 0) = queue c j.
Proof. unfold qz, queue. rewrite zeros_const. reflexivity. Qed.

Lemma retour_g_const_any W c Ls j n : retour_g W c Ls j n (const 0) = retour W c Ls j.
Proof. unfold retour_g, retour. rewrite qz_const_any. reflexivity. Qed.
