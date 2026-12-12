(* Machine 2 : "1 0" en tete de liste (carte F19), mecanisme general.

   Trace (bb6/preuves/machine2, 9 decembre 2026, toutes les listes X essayees, j et c quelconques) :
   depuis  retour_g W c (1 :: 0 :: X) j n R, en 33 pas exactement, la marque 1 et le prefixe "1 0"
   fusionnent :  W A> 0 1111 0 111 0 0 r  devient  W 111 A> 0 1^7 r  (la tete ne lit que ces onze
   cases). Si X = x :: X', r = 1^(3x) blocks X' qz : la machine se trouve devant une marque
   1^(7 + 3x) = 1^(3 (x+2) + 1), la generalisation de la marque 3 (1^10, E2) : le passage suivant
   est un passage E2 generalise sur la liste X', qui rend un retour au mur ordinaire dont le mur est
   W 111 1 (110)^(x+1) 11  (mur_k (x+1) (W 111)), avec la liste pas(X', j). Les passages suivants sont
   ordinaires (fermeture_pm_g) ; une plongee traverse ensuite les marques 110 (carte F3).
   Cas restants (non prouves ici) : X = [] (marque 1^(7 + c + 3j) suivie de zeros : trois lemmes a j
   abstrait), X' commencant par un bloc vide, X' commencant par "1 0". *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 PM.

(* ---------- Fusion de la marque avec le prefixe "1 0" : 33 pas, onze cases lues ---------- *)
Lemma fusion_10 l r :
  l {{A}}> [0;1;1;1;1;0;1;1;1;0;0] *> r -->+ l <* [1;1;1] {{A}}> [0] *> [1]^^7 *> r.
Proof. cbn [lpow]. execute. Qed.

(* Depuis le retour au mur : la liste 1 0 X, X = x :: X', devient la marque 1^(7 + 3x) devant X'. *)
Lemma fusion_10_g W c x X' j n R :
  retour_g W c (1%nat :: O :: x :: X') j n R -->+
  W <* [1;1;1] {{A}}> [0] *> [1]^^(3 * S (S x) + 1) *> blocks X' *> qz c j n R.
Proof.
  unfold retour_g. rewrite blocks_cons, blocks_cons, blocks_cons. cbn [lpow].
  replace (3 * S (S x) + 1) with (7 + 3 * x) by lia. rewrite lpow_add.
  repeat rewrite Str_app_assoc.
  replace ([0;1;1;1;1] *> [0] *> [1;1;1] *> [0] *> [] *> [0] *> [1]^^(3 * x) *> blocks X' *> qz c j n R)
    with ([0;1;1;1;1;0;1;1;1;0;0] *> [1]^^(3 * x) *> blocks X' *> qz c j n R) by reflexivity.
  replace ([0] *> ([1]^^7 ++ [1]^^(3 * x)) *> blocks X' *> qz c j n R)
    with ([0] *> [1]^^7 *> [1]^^(3 * x) *> blocks X' *> qz c j n R) by (rewrite Str_app_assoc; reflexivity).
  apply fusion_10.
Qed.

(* Liste 1 0 X avec X = [] : la marque fusionne avec la queue. *)
Lemma fusion_10_vide W c j n R :
  retour_g W c [1%nat; O] j n R -->+ W <* [1;1;1] {{A}}> [0] *> [1]^^(7 + (c + 3 * j)) *> [0]^^n *> R.
Proof.
  unfold retour_g, qz. rewrite blocks_cons, blocks_cons. cbn [blocks].
  replace (3 * 1) with 3 by lia. replace (3 * 0) with O by lia. cbn [lpow].
  replace ([1]^^(7 + (c + 3 * j))) with ([1]^^7 ++ [1]^^(c + 3 * j)) by (rewrite <- lpow_add; reflexivity).
  repeat rewrite Str_app_assoc.
  replace ([0;1;1;1;1] *> [0] *> [1;1;1] *> [0] *> [] *> [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0;1;1;1;1;0;1;1;1;0;0] *> [1]^^(c + 3 * j) *> [0]^^n *> R) by reflexivity.
  apply fusion_10.
Qed.

(* ---------- La marque 1^(3k + 1) lue vers la droite (generalisation de marker3, k = 3) ---------- *)
Lemma markerk k l r :
  l {{A}}> [0] *> [1]^^(3 * k + 1) *> [0;1] *> r -->* l <* [1] <* [0;1;1]^^k <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite lpow_add. rewrite Str_app_assoc. fol startA. fol rsB. cbn [lpow]. execute.
Qed.

Lemma markerkP k l r :
  l {{A}}> [0] *> [1]^^(3 * k + 1) *> [0;1] *> r -->+ l <* [1] <* [0;1;1]^^k <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite lpow_add. rewrite Str_app_assoc.
  eapply evstep_progress_trans.
  - fol startA. apply rsB.
  - cbn [lpow]. execute.
Qed.

(* Le mur apres la marque 1^(3 (k+1) + 1) : W 1 (110)^k 11, suivi du 0 de la marque 1. *)
Definition mur_k (k : nat) (W : side) : side := W <* [1] <* [0;1;1]^^k <* [1;1].

Lemma mur_k_eq k W : W <* [1] <* [0;1;1]^^(S k) = mur_k k W <* [0].
Proof. unfold mur_k. cbn [lpow]. repeat rewrite Str_app_assoc. reflexivity. Qed.

Lemma mur_k_2 W : mur_k 2 W = mur3 W.
Proof. reflexivity. Qed.

(* ---------- Passage E2 generalise : marque 1^(3 (k+1) + 1), liste L, queue Tj ---------- *)
Theorem E2k_g W c (Hc : offset c) k L j L1 j1 n R : pas L j L1 j1 -> 4 <= n ->
  exists k', k' <= 4 /\
  W {{A}}> [0] *> [1]^^(3 * S k + 1) *> blocks L *> qz c j n R -->+ retour_g (mur_k k W) c L1 j1 (n - k') R.
Proof.
  intros Hp Hn. destruct (core_g c Hc L j L1 j1 Hp n R Hn) as [k' [Hk Hcore]].
  exists k'. split; [exact Hk |].
  destruct (offset_pos c Hc) as [c' Ec]. unfold qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape L (c' + 3 * j) ([0]^^n *> R) (pas_headok _ _ _ _ Hp)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerkP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (qz c j n R).
  fol (Hcore (W <* [1] <* [0;1;1]^^(S k))). rewrite mur_k_eq. unfold retour_g. fin.
Qed.

(* ---------- F19, mecanisme general : 1 0 x X' avec X' ayant un passage ---------- *)
(* Depuis un retour au mur de liste 1 0 x X' : fusion (33 pas) puis passage E2 generalise sur X' ;
   la machine atteint un retour au mur ordinaire de mur  mur_k (S x) (W 111) = W 111 1 (110)^(x+1) 11,
   de liste pas(X'), k' <= 4 zeros consommes. *)
Theorem F19_passage W c (Hc : offset c) x X' j L1 j1 n R : pas X' j L1 j1 -> 4 <= n ->
  exists k', k' <= 4 /\
  retour_g W c (1%nat :: O :: x :: X') j n R -->+ retour_g (mur_k (S x) (W <* [1;1;1])) c L1 j1 (n - k') R.
Proof.
  intros Hp Hn. destruct (E2k_g (W <* [1;1;1]) c Hc (S x) X' j L1 j1 n R Hp Hn) as [k' [Hk H2]].
  exists k'. split; [exact Hk |]. eapply progress_trans; [apply fusion_10_g | exact H2].
Qed.

(* Avec la famille PM : si X' est dans PM et ne commence pas par "1 0", le retour obtenu a sa liste
   dans PM ou commence par un bloc vide suivi d'une liste de PM (debut de plongee sur le mur mur_k). *)
Corollary F19_pm W c (Hc : offset c) x X' j n R : PS X' -> ~ tete10 X' -> 4 <= n ->
  exists k' L1 j1, k' <= 4 /\
  retour_g W c (1%nat :: O :: x :: X') j n R -->+ retour_g (mur_k (S x) (W <* [1;1;1])) c L1 j1 (n - k') R /\
  PS0 L1.
Proof.
  intros HX Ht Hn. destruct (ps_pas X' HX Ht j) as [L1 [j1 [Hp HL1]]].
  destruct (F19_passage W c Hc x X' j L1 j1 n R Hp Hn) as [k' [Hk H]].
  exists k', L1, j1. auto.
Qed.
