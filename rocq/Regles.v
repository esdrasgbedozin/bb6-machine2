(* Machine 2 : les regles d'un passage comme executions de la machine.
   Briques reprises du brouillon (bb6/preuves/brouillon/Machine2Regles.v), adaptees au codage par
   valeurs (Defs.blocks), puis le theoreme [core] : toute derivation de [pas] est realisee par la
   machine, pour tout contexte gauche V (ce qui donne la recursion de la regle B). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs.

(* ---------- Outils ---------- *)
Ltac streq := unfold cblk; cbn [lpow]; repeat rewrite Str_app_assoc; cbn; reflexivity.
Ltac fol H := eapply evstep_trans; [eapply H |].
Lemma sh0 n (r : side) : [0]^^n *> (0 >> r) = 0 >> ([0]^^n *> r).
Proof. exact (lpow_shift' _ n [0] r). Qed.
Lemma sh1 n (r : side) : [1]^^n *> (1 >> r) = 1 >> ([1]^^n *> r).
Proof. exact (lpow_shift' _ n [1] r). Qed.
Lemma sh011 n (r : side) : [0;1;1]^^n *> (0 >> 1 >> 1 >> r) = 0 >> 1 >> 1 >> ([0;1;1]^^n *> r).
Proof. exact (lpow_shift' _ n [0;1;1] r). Qed.
(* Fin d'une execution : egalite de configurations modulo associativite et xs^^n *> xs = xs *> xs^^n. *)
Ltac fin := apply evstep_refl'; cbn [lpow]; repeat rewrite Str_app_assoc; cbn;
  repeat (rewrite sh0 || rewrite sh1 || rewrite sh011); first [reflexivity | lia_refl].

Lemma cblk_S b l : l <* cblk (S b) = l <* cblk b <* [1;1;0].
Proof. streq. Qed.

Lemma cblk_0 l : l <* cblk 0 = l <* [0] <* [1;1] <* [1].
Proof. reflexivity. Qed.

Lemma blocks_S b Ls r : blocks (S b :: Ls) *> r = [0] *> [1]^^(3 * b + 3) *> blocks Ls *> r.
Proof. rewrite blocks_cons. replace (3 * S b) with (3 * b + 3) by lia. reflexivity. Qed.

Lemma rstack_cstack Ls : nz Ls -> forall l, rstack Ls (l <* [0]) = cstack Ls l <* [0].
Proof.
  induction Ls as [|x Ls IH]; intros H l; cbn [rstack cstack].
  - reflexivity.
  - apply nz_cons in H as [Hx H]. destruct x as [|b]; [lia|]. cbn [cstack].
    rewrite <- (IH H). f_equal. streq.
Qed.

(* Forme du debut d'une liste dont le premier chiffre est non nul (ou liste vide). *)
Definition headok (Ls : list nat) : Prop := match Ls with [] => True | x :: _ => 1%nat <= x end.

Lemma nz_headok Ls : nz Ls -> headok Ls.
Proof. destruct Ls; cbn; [auto | intros H; apply nz_cons in H; tauto]. Qed.

Lemma shape Ls n r : headok Ls -> exists r', blocks Ls *> [0] *> [1]^^(S n) *> r = [0;1] *> r'.
Proof.
  intros H. destruct Ls as [|x Ls].
  - exists ([1]^^n *> r). reflexivity.
  - cbn in H. destruct x as [|b]; [lia|]. rewrite blocks_S.
    replace (3 * b + 3) with (S (3 * b + 2)) by lia. cbn [lpow].
    exists ([1]^^(3 * b + 2) *> blocks Ls *> [0] *> [1]^^(S n) *> r). reflexivity.
Qed.

(* ---------- Balayage vers la droite ---------- *)
Lemma rsB3 l r : l {{B}}> [1;1;1] *> r -->* l <* [0;1;1] {{B}}> r.
Proof. execute. Qed.

Lemma rsB k : forall l r, l {{B}}> [1]^^(3 * k) *> r -->* l <* [0;1;1]^^k {{B}}> r.
Proof.
  induction k as [|k IH]; intros l r.
  - fin.
  - replace (3 * S k) with (S (S (S (3 * k)))) by lia. cbn [lpow].
    fol rsB3. fol IH. fin.
Qed.

Lemma startA l r : l {{A}}> [0] *> r -->* l <* [1] {{B}}> r.
Proof. execute. Qed.

Lemma rsBlk k l r : l {{A}}> [0] *> [1]^^(3 * k) *> [0;1] *> r -->* l <* [1] <* [0;1;1]^^k {{A}}> [0;1] *> r.
Proof. fol startA. fol rsB. execute. Qed.

Lemma rsEnd k l r : l {{A}}> [0] *> [1]^^(3 * S k) *> [0;0] *> r -->* l <* [1] <* [0;1;1]^^k <* [1] <{{A}} [1;1;1;1] *> r.
Proof. fol startA. fol rsB. cbn [lpow]. rewrite Str_app_assoc. execute. Qed.

Lemma rsList Ls : nz Ls -> forall l n r,
  l {{A}}> blocks Ls *> [0] *> [1]^^(S n) *> r -->* rstack Ls l {{A}}> [0] *> [1]^^(S n) *> r.
Proof.
  induction Ls as [|x Ls IH]; intros H l n r; cbn [rstack].
  - fin.
  - apply nz_cons in H as [Hx H]. destruct x as [|b]; [lia|].
    rewrite blocks_S. destruct (shape Ls n r (nz_headok Ls H)) as [r' E]. rewrite E.
    replace (3 * b + 3) with (3 * S b) by lia. fol rsBlk. rewrite <- E. apply IH, H.
Qed.

Lemma marker l r : l {{A}}> [0;1;1;1;1] *> [0;1] *> r -->* l <* [0;0;1;1;1] {{A}}> [0;1] *> r.
Proof. execute. Qed.

Lemma markerP l r : l {{A}}> [0;1;1;1;1] *> [0;1] *> r -->+ l <* [0;0;1;1;1] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* ---------- Balayage vers la gauche ---------- *)
Lemma eat1 l r : l <* [1] <{{A}} [1] *> r -->* l <{{A}} [1;0] *> r.
Proof. execute. Qed.

Lemma eat n : forall l r, l <* [1]^^n <* [1] <{{A}} [1] *> r -->* l <{{A}} [1] *> [0]^^(S n) *> r.
Proof.
  induction n as [|n IH]; intros l r.
  - cbn [lpow]. fol eat1. fin.
  - cbn [lpow]. rewrite Str_app_assoc. fol eat1. fol IH. fin.
Qed.

Lemma bounce l r : l <* [0] <{{A}} [1;0;0] *> r -->* l <{{A}} [1;1;1;1] *> r.
Proof. execute. Qed.

Lemma sweepL a c l Y : l <* [0] <* [1]^^(S a) <* [1] <{{A}} [1]^^(S c) *> Y -->*
  l <{{A}} [1;1;1;1] *> [0]^^a *> [1]^^c *> Y.
Proof.
  rewrite (lpow_S c [1]). rewrite Str_app_assoc. fol eat. cbn [lpow]. repeat rewrite Str_app_assoc. fol bounce. fin.
Qed.

Lemma turn0 l r : l <* [0] <* [1] <{{A}} [1;1] *> r -->* l <* [0;1] {{A}}> [0;1] *> r.
Proof. execute. Qed.

Lemma turn k l r : l <* [0] <* [1] <{{A}} [1]^^(3 * k + 4) *> [0;0] *> r -->*
  l <* [1;0;1] <* [0;1;1]^^k <* [1] <{{A}} [1;1;1;1] *> r.
Proof.
  replace (3 * k + 4) with (2 + (3 * k + 2)) by lia. rewrite lpow_add. rewrite Str_app_assoc.
  change ([1]^^2) with [1;1]. fol turn0.
  replace ([0;1] *> [1]^^(3 * k + 2) *> [0;0] *> r) with ([0] *> [1]^^(3 * S k) *> [0;0] *> r)
    by (replace (3 * S k) with (1 + (3 * k + 2)) by lia; rewrite lpow_add; reflexivity).
  fol rsEnd. fin.
Qed.

(* ---------- Fin de la queue pour les trois decalages ----------
   Depuis la tete sur le 0 qui precede la queue 1^(c+3j), jusqu'a la forme attendue par [finale] :
   pile  l 1 (011)^j 111, tete sur le dernier 1, S c uns a droite. *)
Ltac eqs := cbn [lpow]; repeat rewrite Str_app_assoc; cbn;
  repeat (rewrite sh0 || rewrite sh1 || rewrite sh011); first [reflexivity | lia_refl].

(* c = 6 (r = 0) : demi-tour rsEnd, puis turn 0, puis sweepL. *)
Lemma tailA6 j l r : l {{A}}> [0] *> [1]^^(6 + 3 * j) *> [0;0;0;0] *> r -->*
  l <* [1] <* [0;1;1]^^j <* [1;1;1] <{{A}} [1]^^(S 6) *> r.
Proof.
  replace (6 + 3 * j) with (3 * S (S j)) by lia.
  replace ([0;0;0;0] *> r) with ([0;0] *> [0;0] *> r) by reflexivity.
  fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
  replace (l <* [1] <* [0; 1; 1] ^^ j <* [0; 1; 1] <* [1])
    with (l <* [1] <* [0; 1; 1] ^^ j <* [1;1] <* [0] <* [1]) by reflexivity.
  fol (turn 0). cbn [lpow].
  replace (l <* [1] <* [0; 1; 1] ^^ j <* [1; 1] <* [1; 0; 1] <* [] <* [1])
    with (l <* [1] <* [0; 1; 1] ^^ j <* [1;1;1] <* [0] <* [1]^^(S 0) <* [1]) by reflexivity.
  fol (sweepL 0 3). fin.
Qed.

(* c = 7 (r = 1) : la queue vaut 3(j+2) + 1 ; apres le balayage B il reste un 1 isole. *)
Lemma tail7mid l r : l <* [0;1;1] <* [0;1;1] {{B}}> [1] *> [0;0;0;0] *> r -->*
  l <* [0;1;1;1] <* [1;1] <{{A}} [1]^^5 *> r.
Proof. execute. Qed.

Lemma tailA7 j l r : l {{A}}> [0] *> [1]^^(7 + 3 * j) *> [0;0;0;0] *> r -->*
  l <* [1] <* [0;1;1]^^j <* [1;1;1] <{{A}} [1]^^(S 7) *> r.
Proof.
  fol startA.
  replace ([1]^^(7 + 3 * j) *> [0;0;0;0] *> r) with ([1]^^(3 * S (S j)) *> [1] *> [0;0;0;0] *> r)
    by (replace (7 + 3 * j) with (3 * S (S j) + 1) by lia; rewrite lpow_add; eqs).
  fol rsB.
  replace (l <* [1] <* [0;1;1]^^(S (S j))) with (l <* [1] <* [0;1;1]^^j <* [0;1;1] <* [0;1;1]) by eqs.
  fol tail7mid.
  replace (l <* [1] <* [0;1;1]^^j <* [0;1;1;1] <* [1;1])
    with (l <* [1] <* [0;1;1]^^j <* [1;1;1] <* [0] <* [1]^^(S 0) <* [1]) by reflexivity.
  fol (sweepL 0 4). fin.
Qed.

(* c = 2 (r = -4) : la queue vaut 3j + 2 ; apres le balayage B il reste 1 1. *)
Lemma tail2mid l r : l {{B}}> [1;1;0;0;0;0] *> r -->* l <* [1;1;1] <{{A}} [1;1;1] *> r.
Proof. execute. Qed.

Lemma tailA2 j l r : l {{A}}> [0] *> [1]^^(2 + 3 * j) *> [0;0;0;0] *> r -->*
  l <* [1] <* [0;1;1]^^j <* [1;1;1] <{{A}} [1]^^(S 2) *> r.
Proof.
  fol startA.
  replace ([1]^^(2 + 3 * j) *> [0;0;0;0] *> r) with ([1]^^(3 * j) *> [1;1;0;0;0;0] *> r)
    by (replace (2 + 3 * j) with (3 * j + 2) by lia; rewrite lpow_add; eqs).
  fol rsB. fol tail2mid. fin.
Qed.

Lemma tailA c (Hc : offset c) j l r : l {{A}}> [0] *> [1]^^(c + 3 * j) *> [0;0;0;0] *> r -->*
  l <* [1] <* [0;1;1]^^j <* [1;1;1] <{{A}} [1]^^(S c) *> r.
Proof. destruct Hc as [E | [E | E]]; subst c; [apply tailA6 | apply tailA7 | apply tailA2]. Qed.

Lemma cblk_sweep b : forall c l Y, l <* cblk b <{{A}} [1]^^(S c) *> Y -->* l <{{A}} [1;1;1;1] *> [0] *> [1]^^(3 * b + c) *> Y.
Proof.
  induction b as [|b IH]; intros c l Y.
  - rewrite cblk_0. fol (sweepL 1 c). fin.
  - rewrite cblk_S. replace (l <* cblk b <* [1;1;0]) with (l <* cblk b <* [0] <* [1]^^(S 0) <* [1]) by reflexivity.
    fol (sweepL 0 c). cbn [lpow].
    replace ([1;1;1;1] *> [] *> [1]^^c *> Y) with ([1]^^(S (c + 3)) *> Y)
      by (replace (S (c + 3)) with (4 + c) by lia; rewrite lpow_add; reflexivity).
    fol IH. replace (3 * S b + c) with (3 * b + (c + 3)) by lia. fin.
Qed.

Lemma cstack_sweep Ls : nz Ls -> forall l Y,
  cstack Ls l <{{A}} [1;1;1;1] *> Y -->* l <{{A}} [1;1;1;1] *> blocks Ls *> Y.
Proof.
  induction Ls as [|x Ls IH]; intros H l Y; cbn [cstack].
  - fin.
  - apply nz_cons in H as [Hx H]. destruct x as [|b]; [lia|]. cbn [cstack].
    fol (IH H). fol (cblk_sweep b 3). rewrite blocks_S. fin.
Qed.

(* Fin commune : la pile est  rstack Ls (W <* [0]) <* [1] <* [0;1;1]^^j <* [1;1;1], tete sur le dernier 1,
   curseur de S c uns a droite. Le balayage emet le bloc j puis les blocs de Ls. *)
Lemma finale Ls (H : nz Ls) W j c Y :
  rstack Ls (W <* [0]) <* [1] <* [0;1;1]^^j <* [1;1;1] <{{A}} [1]^^(S c) *> Y -->*
  W <{{A}} [1;1;1;1] *> blocks Ls *> [0] *> [1]^^(3 * j) *> [0] *> [1]^^c *> Y.
Proof.
  rewrite (rstack_cstack Ls H). destruct j as [|j].
  - cbn [lpow]. replace (cstack Ls W <* [0] <* [1] <* [] <* [1;1;1]) with (cstack Ls W <* [0] <* [1]^^(S 2) <* [1]) by reflexivity.
    fol (sweepL 2 c). fol (cstack_sweep Ls H). fin.
  - cbn [lpow]. rewrite Str_app_assoc.
    replace (cstack Ls W <* [0] <* [1] <* [0; 1; 1] ^^ j <* [0; 1; 1] <* [1; 1; 1])
      with (cstack Ls W <* cblk j <* [0] <* [1]^^(S 1) <* [1]) by streq.
    fol (sweepL 1 c). fol (cblk_sweep j 3). fol (cstack_sweep Ls H).
    replace (3 * S j) with (3 * j + 3) by lia. fin.
Qed.

(* ---------- Regle A (apres la marque) : aucun bloc vide.  Ls Tj -> Ls j T0 ---------- *)
Lemma coreA V Ls (H : nz Ls) c (Hc : offset c) j r :
  V <* [0] {{A}}> blocks Ls *> [0] *> [1]^^(c + 3 * j) *> [0;0;0;0] *> r -->*
  V <{{A}} [1;1;1;1] *> blocks Ls *> [0] *> [1]^^(3 * j) *> [0] *> [1]^^c *> r.
Proof.
  destruct (offset_pos c Hc) as [c' Ec].
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  fol (rsList Ls H). replace (S (c' + 3 * j)) with (c + 3 * j) by lia.
  fol (tailA c Hc j). fol (finale Ls H V j c r). fin.
Qed.

(* ---------- Regle C (apres la marque) : P a 1 0 [1^m ...] -> P 0 1^(3a+6+m) ... ---------- *)
Lemma Cturn l r : l {{A}}> [0;1;1;1;0;0] *> r -->* l <* [1;1] <{{A}} [1;1;1;1] *> r.
Proof. execute. Qed.

Lemma sweepC V P (H : nz P) a m r :
  V <* [0] {{A}}> blocks P *> [0] *> [1]^^(3 * S a) *> [0;1;1;1;0;0] *> [1]^^m *> r -->*
  V <{{A}} [1;1;1;1] *> blocks P *> [0] *> [1]^^(3 * a + 6 + m) *> r.
Proof.
  replace (3 * S a) with (S (3 * a + 2)) by lia.
  fol (rsList P H). replace (S (3 * a + 2)) with (3 * S a) by lia.
  replace ([0;1;1;1;0;0] *> [1]^^m *> r) with ([0;1] *> [1;1;0;0] *> [1]^^m *> r) by reflexivity.
  fol rsBlk.
  replace ([0;1] *> [1;1;0;0] *> [1]^^m *> r) with ([0;1;1;1;0;0] *> [1]^^m *> r) by reflexivity.
  fol Cturn. cbn [lpow]. rewrite Str_app_assoc.
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ a <* [0; 1; 1] <* [1; 1])
    with (rstack P (V <* [0]) <* [1] <* [0;1;1]^^a <* [1;1] <* [0] <* [1]^^(S 0) <* [1]) by streq.
  rewrite (rstack_cstack P H).
  replace (cstack P V <* [0] <* [1] <* [0;1;1]^^a <* [1;1]) with (cstack P V <* cblk a) by streq.
  replace ([1;1;1;1] *> [1]^^m *> r) with ([1]^^(S (3 + m)) *> r)
    by (replace (S (3 + m)) with (4 + m) by lia; rewrite lpow_add; reflexivity).
  fol (sweepL 0 (3 + m)). cbn [lpow].
  replace ([1;1;1;1] *> [] *> [1]^^(3 + m) *> r) with ([1]^^(S (6 + m)) *> r)
    by (replace (S (6 + m)) with (4 + (3 + m)) by lia; rewrite lpow_add; reflexivity).
  fol (cblk_sweep a (6 + m)). fol (cstack_sweep P H).
  replace (3 * a + 6 + m) with (3 * a + (6 + m)) by lia. fin.
Qed.

(* ---------- Regle B generale (apres la marque) ---------- *)

(* Apres le bloc n vient le bloc vide puis X Tj ; le demi-tour consomme "0 0" et laisse R ;
   repartir sur "0 1 1 1 R" revient a lire la liste bump X j. *)
Lemma bump_shape c X j : exists R,
  blocks (O :: X) *> queue c j = [0;0] *> R /\
  [0;1;1;1] *> R = blocks (fst (bump X j)) *> queue c (snd (bump X j)).
Proof.
  destruct X as [|b Y]; cbn [bump fst snd].
  - exists ([1]^^(c + 3 * j) *> const 0). unfold queue. cbn [blocks blk lpow]. split.
    + reflexivity.
    + replace ([1]^^(c + 3 * S j)) with ([1]^^3 ++ [1]^^(c + 3 * j))
        by (rewrite <- lpow_add; f_equal; lia). reflexivity.
  - exists ([1]^^(3 * b) *> blocks Y *> queue c j). split.
    + rewrite blocks_cons, blocks_cons. reflexivity.
    + rewrite blocks_cons. replace (3 * S b) with (3 + 3 * b) by lia. rewrite lpow_add. reflexivity.
Qed.

Lemma coreB V P (H : nz P) c m X j X' j' :
  (forall V', V' <* [0] {{A}}> blocks (fst (bump X j)) *> queue c (snd (bump X j)) -->*
              V' <{{A}} [1;1;1;1] *> blocks X' *> queue c j') ->
  V <* [0] {{A}}> blocks (P ++ S (S m) :: O :: X) *> queue c j -->*
  V <{{A}} [1;1;1;1] *> blocks (P ++ m :: 1%nat :: X') *> queue c j'.
Proof.
  intros Hsub. rewrite blocks_app_r, blocks_cons.
  destruct (bump_shape c X j) as [R [E1 E2]]. rewrite E1.
  replace (3 * S (S m)) with (S (3 * m + 5)) by lia.
  fol (rsList P H). replace (S (3 * m + 5)) with (3 * S (S m)) by lia.
  fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [0; 1; 1] <* [1])
    with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1;1] <* [0] <* [1]) by reflexivity.
  replace ([1;1;1;1] *> R) with ([1;1] *> [1;1] *> R) by reflexivity.
  fol turn0.
  replace ([0;1] *> [1;1] *> R) with ([0;1;1;1] *> R) by reflexivity. rewrite E2.
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1] <* [0; 1])
    with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1; 1] <* [0]) by reflexivity.
  fol Hsub.
  replace ([1;1;1;1] *> blocks X' *> queue c j') with ([1]^^(S 3) *> blocks X' *> queue c j') by reflexivity.
  fol (finale P H V m 3).
  rewrite blocks_app_r, blocks_cons, blocks_cons. fin.
Qed.

(* ---------- Theoreme central : toute derivation de pas est realisee par la machine ---------- *)
Theorem core c (Hc : offset c) Ls j Ls' j' : pas Ls j Ls' j' -> forall V,
  V <* [0] {{A}}> blocks Ls *> queue c j -->* V <{{A}} [1;1;1;1] *> blocks Ls' *> queue c j'.
Proof.
  intros Hp. induction Hp as [Ls j H | P m X j X' j' H Hsub IH | P a j H | P a b Y j H]; intros V.
  - (* A *) rewrite queue_z. fol (coreA V Ls H c Hc j). rewrite blocks_app_r, blocks_cons. unfold queue. fin.
  - (* B *) apply coreB; assumption.
  - (* C0 *) rewrite blocks_app_r, !blocks_cons. unfold queue.
    fol (sweepC V P H a (c + 3 * j)). unfold queue.
    replace (3 * a + 6 + (c + 3 * j)) with (c + 3 * (S a + 1 + j)) by lia. fin.
  - (* C1 *) rewrite blocks_app_r, !blocks_cons.
    fol (sweepC V P H a (3 * S b)). rewrite blocks_app_r, blocks_cons.
    replace (3 * a + 6 + 3 * S b) with (3 * (S a + 1 + S b)) by lia. fin.
Qed.

(* ---------- Un passage complet : de la marque au retour suivant, le mur a grandi de 3 ---------- *)
Lemma nz_app_headok P x Ls : nz P -> 1%nat <= x -> headok (P ++ x :: Ls).
Proof. intros H Hx. destruct P as [|y P]; cbn; [exact Hx | apply nz_cons in H; tauto]. Qed.

Lemma pas_headok Ls j Ls' j' : pas Ls j Ls' j' -> headok Ls.
Proof.
  intros Hp. destruct Hp.
  - apply nz_headok; assumption.
  - apply nz_app_headok; [assumption | lia].
  - apply nz_app_headok; [assumption | lia].
  - apply nz_app_headok; [assumption | lia].
Qed.

Theorem passage W c (Hc : offset c) Ls j Ls' j' : pas Ls j Ls' j' ->
  retour W c Ls j -->+ retour (W <* [1;1;1]) c Ls' j'.
Proof.
  intros Hp. destruct (offset_pos c Hc) as [c' Ec]. unfold retour at 1. unfold queue.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape Ls (c' + 3 * j) (const 0) (pas_headok _ _ _ _ Hp)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (queue c j).
  replace (W <* [0;0;1;1;1]) with (W <* [0;1;1;1] <* [0]) by reflexivity.
  fol (core c Hc Ls j Ls' j' Hp). rewrite retour_eq. fin.
Qed.

(* Le cas r = 0 (queue 1^(6+3j)) tel qu'il etait enonce avant la generalisation. *)
Corollary passage_r0 W Ls j Ls' j' : pas Ls j Ls' j' ->
  retour W 6 Ls j -->+ retour (W <* [1;1;1]) 6 Ls' j'.
Proof. apply passage. left. reflexivity. Qed.

(* ---------- E1 : bord gauche. Marque 1 et liste 1 0 1 Z -> marque 3 (1^10) et liste Z ----------
   Enonce avec contexte droit explicite : la tete ne lit que les deux premieres cases de Z (ou le debut
   de la queue), aucun zero du contexte n'est lu (n quelconque, aucun zero consomme). *)
Theorem E1_g W c (Hc : offset c) Z j n R : headok Z ->
  retour_g W c (1%nat :: O :: 1%nat :: Z) j n R -->+ W <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks Z *> qz c j n R.
Proof.
  intros HZ. destruct (offset_pos c Hc) as [c' Ec].
  unfold retour_g, qz. rewrite blocks_cons, blocks_cons, blocks_cons. cbn [lpow].
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape Z (c' + 3 * j) ([0]^^n *> R) HZ) as [r' E]. rewrite E.
  execute.
Qed.

Corollary E1 W c (Hc : offset c) Z j : headok Z ->
  retour W c (1%nat :: O :: 1%nat :: Z) j -->+ W <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks Z *> queue c j.
Proof.
  intros HZ. rewrite <- (retour_g_const W c _ j), <- (qz_const c j). apply E1_g; assumption.
Qed.

Corollary E1_r0 W Z j : headok Z ->
  retour W 6 (1%nat :: O :: 1%nat :: Z) j -->+ W <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks Z *> queue 6 j.
Proof. apply E1. left. reflexivity. Qed.

(* ---------- Le theoreme central avec contexte droit explicite (qz) ----------
   Memes preuves que [bump_shape], [coreB], [core], [passage] : la queue est suivie de n >= 4 zeros
   puis d'un contexte R quelconque, jamais lu. La regle A consomme quatre zeros (k = 4), les regles B
   et C aucun (k = 0). C'est ce qu'exige la jonction du fond (Jonction.v), ou le contexte droit n'est
   pas const 0. *)
Lemma bump_shape_g c X j n R : exists R',
  blocks (O :: X) *> qz c j n R = [0;0] *> R' /\
  [0;1;1;1] *> R' = blocks (fst (bump X j)) *> qz c (snd (bump X j)) n R.
Proof.
  destruct X as [|b Y]; cbn [bump fst snd].
  - exists ([1]^^(c + 3 * j) *> [0]^^n *> R). unfold qz. cbn [blocks blk lpow]. split.
    + reflexivity.
    + replace ([1]^^(c + 3 * S j)) with ([1]^^3 ++ [1]^^(c + 3 * j))
        by (rewrite <- lpow_add; f_equal; lia). reflexivity.
  - exists ([1]^^(3 * b) *> blocks Y *> qz c j n R). split.
    + rewrite blocks_cons, blocks_cons. reflexivity.
    + rewrite blocks_cons. replace (3 * S b) with (3 + 3 * b) by lia. rewrite lpow_add. reflexivity.
Qed.

Lemma coreB_g V P (H : nz P) c m X j X' j' n n' R :
  (forall V', V' <* [0] {{A}}> blocks (fst (bump X j)) *> qz c (snd (bump X j)) n R -->*
              V' <{{A}} [1;1;1;1] *> blocks X' *> qz c j' n' R) ->
  V <* [0] {{A}}> blocks (P ++ S (S m) :: O :: X) *> qz c j n R -->*
  V <{{A}} [1;1;1;1] *> blocks (P ++ m :: 1%nat :: X') *> qz c j' n' R.
Proof.
  intros Hsub. rewrite blocks_app_r, blocks_cons.
  destruct (bump_shape_g c X j n R) as [R' [E1 E2]]. rewrite E1.
  replace (3 * S (S m)) with (S (3 * m + 5)) by lia.
  fol (rsList P H). replace (S (3 * m + 5)) with (3 * S (S m)) by lia.
  fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [0; 1; 1] <* [1])
    with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1;1] <* [0] <* [1]) by reflexivity.
  replace ([1;1;1;1] *> R') with ([1;1] *> [1;1] *> R') by reflexivity.
  fol turn0.
  replace ([0;1] *> [1;1] *> R') with ([0;1;1;1] *> R') by reflexivity. rewrite E2.
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1] <* [0; 1])
    with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1; 1] <* [0]) by reflexivity.
  fol Hsub.
  replace ([1;1;1;1] *> blocks X' *> qz c j' n' R) with ([1]^^(S 3) *> blocks X' *> qz c j' n' R) by reflexivity.
  fol (finale P H V m 3).
  rewrite blocks_app_r, blocks_cons, blocks_cons. fin.
Qed.

Theorem core_g c (Hc : offset c) Ls j Ls' j' : pas Ls j Ls' j' -> forall n R, 4 <= n ->
  exists k, k <= 4 /\ forall V,
  V <* [0] {{A}}> blocks Ls *> qz c j n R -->* V <{{A}} [1;1;1;1] *> blocks Ls' *> qz c j' (n - k) R.
Proof.
  intros Hp. induction Hp as [Ls j H | P m X j X' j' H Hsub IH | P a j H | P a b Y j H]; intros n R Hn.
  - (* A : quatre zeros consommes *)
    exists 4. split; [lia |]. intros V. rewrite (qz_4 c j n R Hn).
    fol (coreA V Ls H c Hc j). rewrite blocks_app_r, blocks_cons. unfold qz. fin.
  - (* B : comme le sous-passage *)
    destruct (IH n R Hn) as [k [Hk Hs]]. exists k. split; [exact Hk |]. intros V.
    apply coreB_g; [assumption | exact Hs].
  - (* C0 : aucun zero consomme *)
    exists O. split; [lia |]. intros V. rewrite blocks_app_r, !blocks_cons. unfold qz.
    fol (sweepC V P H a (c + 3 * j)). unfold qz.
    replace (3 * a + 6 + (c + 3 * j)) with (c + 3 * (S a + 1 + j)) by lia.
    replace (n - O) with n by lia. fin.
  - (* C1 *)
    exists O. split; [lia |]. intros V. rewrite blocks_app_r, !blocks_cons.
    fol (sweepC V P H a (3 * S b)). rewrite blocks_app_r, blocks_cons.
    replace (3 * a + 6 + 3 * S b) with (3 * (S a + 1 + S b)) by lia.
    replace (n - O) with n by lia. fin.
Qed.

(* Un passage complet avec contexte droit explicite : n >= 4 zeros apres la queue, k <= 4 consommes. *)
Theorem passage_g W c (Hc : offset c) Ls j Ls' j' n R : pas Ls j Ls' j' -> 4 <= n ->
  exists k, k <= 4 /\ retour_g W c Ls j n R -->+ retour_g (W <* [1;1;1]) c Ls' j' (n - k) R.
Proof.
  intros Hp Hn. destruct (core_g c Hc Ls j Ls' j' Hp n R Hn) as [k [Hk Hc']].
  exists k. split; [exact Hk |].
  destruct (offset_pos c Hc) as [c' Ec]. unfold retour_g at 1. unfold qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape Ls (c' + 3 * j) ([0]^^n *> R) (pas_headok _ _ _ _ Hp)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (qz c j n R).
  replace (W <* [0;0;1;1;1]) with (W <* [0;1;1;1] <* [0]) by reflexivity.
  fol (Hc' (W <* [0;1;1;1])). rewrite retour_g_eq. fin.
Qed.
