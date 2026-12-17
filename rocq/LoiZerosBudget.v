(* Machine 2 : le budget de zeros d'un niveau, exact (seance Fable 15, 17 decembre 2026, Claude Fable 5.1).

   Mesure du matin (bb6/invariant/seance23/course-RESULTATS.md) : dans la vraie trajectoire, n (les zeros apres la
   queue) ne change pas d'un retour au suivant dans 44 197 cas sur 44 906, baisse de 4 dans 78 cas ; les morts lues sans
   ambiguite ont toutes n >= 10 (minimum : la famille figee8, [0; 1; 1] T0 c = 2).

   Ce que dit la machine (Regles.core_g) : un passage qui finit par la regle A consomme EXACTEMENT quatre zeros, un
   passage qui finit par la regle C n'en consomme aucun ; la regle B transmet la consommation du sous-passage. Les
   passages « qui ne touchent pas aux zeros » sont donc les passages C (dans le moule, la plupart). Ce fichier :

   1. [pasA] / [pasC] : la relation pas coupee en deux selon la regle du fond (A ou C) ; pas = pasA ou pasC
      (pas_A_ou_C). Consommation exacte : core_A_g, core_C_g, passage_A_g (n - 4), passage_C_g (n inchange, sans
      hypothese sur n), E2_A_g, E2_C_g (meme chose pour le premier passage apres E1 ; E1 lui-meme ne consomme rien :
      Regles.E1_g).
   2. [chaineAC p a] : p passages ordinaires dont a finissent par la regle A. chaineAC_g : le mur recoit 1^(3p) et
      EXACTEMENT 4a zeros sont consommes (des que 4a <= n). Budget.chaine_g (au plus 4p) en est un affaiblissement
      (chaine_chaineAC, chaineAC_chaine).
   3. [loi_zeros_niveau] : un niveau ne avec n0 >= 8 + 4a zeros, qui fait une chaine a a passages de regle A, a encore
      n0 - 4a >= 8 zeros apres sa queue : la conclusion de LoiZeros.LoiZeros, pour ce retour (prouve).
   4. [Naissance8] : l'HYPOTHESE qui reste, nommee et exacte. Tout retour mort atteint depuis le ruban vide est la fin
      d'une chaineAC partie d'un retour ne (atteint lui aussi) avec n0 >= 8 + 4a zeros. Theoreme
      [Naissance8_LoiZeros] : Naissance8 -> LoiZeros. C'est strictement plus faible que LoiZeros : elle ne parle que
      du budget a la naissance, la consommation pendant le niveau est prouvee.
   5. Pour les niveaux nes d'une remontee (le cas le plus frequent) le budget de naissance est connu :
      Budget.fond_rstack_11_plein donne 3p + 2 zeros (p = passages ordinaires du niveau mange), la jonction en prend
      k' <= 4 (Jonction.jonction). [remontee_chaine_exact] : la mort d'un tel niveau apres une chaineAC a a passages A
      a exactement 3p + 2 - k' - 4a zeros. L'hypothese se reduit alors a la COURSE arithmetique
      4a + k' + 6 <= 3p ([course_remontee]) : « le niveau mange a fait assez de passages pour payer les passages A du
      niveau qui meurt ». Mesure : les niveaux qui meurent sont tres courts (q = 1 ou 2 presque toujours, a <= q), et le
      niveau mange en fait au moins 10 (course-RESULTATS.md), la marge est large ; rien de cela n'est prouve.
   6. Transmission des huit zeros (CtxN8) aux deux autres morts (point 2 de la seance) : mort en vestige [1; 0] T0
      ([mort_vestige_exact], [mort_vestige_ctx8] : quatre zeros consommes, il faut n >= 12 ; mesure reelle : n >= 78 sur
      les 60 morts [1; 0] lues) ; mort d'une remontee au fond, liste 0 :: S y1 :: Y' a queue vide
      ([mort_remontee_exact], [mort_remontee_ctx8] : aucun zero consomme, le coeur RC_remontee est suivi des m zeros du
      budget).

   Aucune definition validee n'est modifiee ; aucun Axiom, aucun Admitted. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles E2 Plongee DefsK FermetureK PlongeeK Jonction Budget VestigeF8 CtxNaissance LoiZeros.

(* ---------- 1. Les deux sortes de passage : regle A au fond, ou regle C au fond ---------- *)
Inductive pasA : list nat -> nat -> list nat -> nat -> Prop :=
| pasA_A : forall Ls j, nz Ls -> pasA Ls j (Ls ++ [j]) 0
| pasA_B : forall P m X j X' j', nz P -> pasA (fst (bump X j)) (snd (bump X j)) X' j' ->
    pasA (P ++ S (S m) :: O :: X) j (P ++ m :: 1%nat :: X') j'.

Inductive pasC : list nat -> nat -> list nat -> nat -> Prop :=
| pasC_C0 : forall P a j, nz P -> pasC (P ++ [S a; 1%nat; O]) j P (S a + 1 + j)
| pasC_C1 : forall P a b Y j, nz P -> pasC (P ++ S a :: 1%nat :: O :: S b :: Y) j (P ++ (S a + 1 + S b) :: Y) j
| pasC_B : forall P m X j X' j', nz P -> pasC (fst (bump X j)) (snd (bump X j)) X' j' ->
    pasC (P ++ S (S m) :: O :: X) j (P ++ m :: 1%nat :: X') j'.

Lemma pasA_pas Ls j Ls' j' : pasA Ls j Ls' j' -> pas Ls j Ls' j'.
Proof. intros H. induction H; [apply pas_A; assumption | apply pas_B; assumption]. Qed.

Lemma pasC_pas Ls j Ls' j' : pasC Ls j Ls' j' -> pas Ls j Ls' j'.
Proof. intros H. induction H; [apply pas_C0; assumption | apply pas_C1; assumption | apply pas_B; assumption]. Qed.

Theorem pas_A_ou_C Ls j Ls' j' : pas Ls j Ls' j' -> pasA Ls j Ls' j' \/ pasC Ls j Ls' j'.
Proof.
  intros H. induction H as [Ls j H | P m X j X' j' H _ [IH | IH] | P a j H | P a b Y j H].
  - left. apply pasA_A; assumption.
  - left. apply pasA_B; assumption.
  - right. apply pasC_B; assumption.
  - right. apply pasC_C0; assumption.
  - right. apply pasC_C1; assumption.
Qed.

(* ---------- 2. Consommation exacte : quatre zeros pour A, aucun pour C ---------- *)
Theorem core_A_g c (Hc : offset c) Ls j Ls' j' : pasA Ls j Ls' j' -> forall n R, 4 <= n -> forall V,
  V <* [0] {{A}}> blocks Ls *> qz c j n R -->* V <{{A}} [1;1;1;1] *> blocks Ls' *> qz c j' (n - 4) R.
Proof.
  intros Hp. induction Hp as [Ls j H | P m X j X' j' H Hsub IH]; intros n R Hn V.
  - rewrite (qz_4 c j n R Hn). fol (coreA V Ls H c Hc j). rewrite blocks_app_r, blocks_cons. unfold qz. fin.
  - apply coreB_g; [assumption | intros V'; apply IH; exact Hn].
Qed.

(* Aucune hypothese sur n : la regle C ne lit aucun zero du contexte. *)
Theorem core_C_g c Ls j Ls' j' : pasC Ls j Ls' j' -> forall n R V,
  V <* [0] {{A}}> blocks Ls *> qz c j n R -->* V <{{A}} [1;1;1;1] *> blocks Ls' *> qz c j' n R.
Proof.
  intros Hp. induction Hp as [P a j H | P a b Y j H | P m X j X' j' H Hsub IH]; intros n R V.
  - rewrite blocks_app_r, !blocks_cons. unfold qz. fol (sweepC V P H a (c + 3 * j)). unfold qz.
    replace (3 * a + 6 + (c + 3 * j)) with (c + 3 * (S a + 1 + j)) by lia. fin.
  - rewrite blocks_app_r, !blocks_cons. fol (sweepC V P H a (3 * S b)). rewrite blocks_app_r, blocks_cons.
    replace (3 * a + 6 + 3 * S b) with (3 * (S a + 1 + S b)) by lia. fin.
  - apply coreB_g; [assumption | intros V'; apply IH].
Qed.

(* Le passage complet (marque, noyau, retour) pour un noyau exact quelconque : preuve de Regles.passage_g. *)
Lemma passage_noyau_g W c (Hc : offset c) Ls j Ls' j' n n' R : headok Ls ->
  (forall V, V <* [0] {{A}}> blocks Ls *> qz c j n R -->* V <{{A}} [1;1;1;1] *> blocks Ls' *> qz c j' n' R) ->
  retour_g W c Ls j n R -->+ retour_g (W <* [1;1;1]) c Ls' j' n' R.
Proof.
  intros Hh Hcore. destruct (offset_pos c Hc) as [c' Ec]. unfold retour_g at 1. unfold qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape Ls (c' + 3 * j) ([0]^^n *> R) Hh) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (qz c j n R).
  replace (W <* [0;0;1;1;1]) with (W <* [0;1;1;1] <* [0]) by reflexivity.
  fol (Hcore (W <* [0;1;1;1])). rewrite retour_g_eq. fin.
Qed.

Theorem passage_A_g W c (Hc : offset c) Ls j Ls' j' n R : pasA Ls j Ls' j' -> 4 <= n ->
  retour_g W c Ls j n R -->+ retour_g (W <* [1;1;1]) c Ls' j' (n - 4) R.
Proof.
  intros Hp Hn.
  apply (passage_noyau_g W c Hc Ls j Ls' j' n (n - 4) R (pas_headok _ _ _ _ (pasA_pas _ _ _ _ Hp))).
  exact (core_A_g c Hc Ls j Ls' j' Hp n R Hn).
Qed.

Theorem passage_C_g W c (Hc : offset c) Ls j Ls' j' n R : pasC Ls j Ls' j' ->
  retour_g W c Ls j n R -->+ retour_g (W <* [1;1;1]) c Ls' j' n R.
Proof.
  intros Hp.
  apply (passage_noyau_g W c Hc Ls j Ls' j' n n R (pas_headok _ _ _ _ (pasC_pas _ _ _ _ Hp))).
  exact (core_C_g c Ls j Ls' j' Hp n R).
Qed.

(* Le premier passage apres E1 (marque 1^10, E2.E2_g), avec le noyau exact. *)
Lemma E2_noyau_g W c (Hc : offset c) L j L1 j1 n n' R : headok L ->
  (forall V, V <* [0] {{A}}> blocks L *> qz c j n R -->* V <{{A}} [1;1;1;1] *> blocks L1 *> qz c j1 n' R) ->
  W {{A}}> [0] *> [1]^^10 *> blocks L *> qz c j n R -->+ retour_g (mur3 W) c L1 j1 n' R.
Proof.
  intros Hh Hcore. destruct (offset_pos c Hc) as [c' Ec]. unfold qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape L (c' + 3 * j) ([0]^^n *> R) Hh) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply marker3P |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (qz c j n R).
  fol (Hcore (W <* [1] <* [0;1;1]^^3)). rewrite mur3_eq. unfold retour_g. fin.
Qed.

Theorem E2_A_g W c (Hc : offset c) L j L1 j1 n R : pasA L j L1 j1 -> 4 <= n ->
  W {{A}}> [0] *> [1]^^10 *> blocks L *> qz c j n R -->+ retour_g (mur3 W) c L1 j1 (n - 4) R.
Proof.
  intros Hp Hn. apply (E2_noyau_g W c Hc L j L1 j1 n (n - 4) R (pas_headok _ _ _ _ (pasA_pas _ _ _ _ Hp))).
  exact (core_A_g c Hc L j L1 j1 Hp n R Hn).
Qed.

Theorem E2_C_g W c (Hc : offset c) L j L1 j1 n R : pasC L j L1 j1 ->
  W {{A}}> [0] *> [1]^^10 *> blocks L *> qz c j n R -->+ retour_g (mur3 W) c L1 j1 n R.
Proof.
  intros Hp. apply (E2_noyau_g W c Hc L j L1 j1 n n R (pas_headok _ _ _ _ (pasC_pas _ _ _ _ Hp))).
  exact (core_C_g c L j L1 j1 Hp n R).
Qed.

(* ---------- 3. Chaines comptees : p passages dont a de regle A ---------- *)
Inductive chaineAC : nat -> nat -> list nat -> nat -> list nat -> nat -> Prop :=
| cAC_0 : forall Ls j, chaineAC 0 0 Ls j Ls j
| cAC_A : forall p a Ls j L1 j1 Ls' j', pasA Ls j L1 j1 -> chaineAC p a L1 j1 Ls' j' -> chaineAC (S p) (S a) Ls j Ls' j'
| cAC_C : forall p a Ls j L1 j1 Ls' j', pasC Ls j L1 j1 -> chaineAC p a L1 j1 Ls' j' -> chaineAC (S p) a Ls j Ls' j'.

Lemma chaineAC_chaine p a Ls j Ls' j' : chaineAC p a Ls j Ls' j' -> chaine p Ls j Ls' j'.
Proof.
  intros H. induction H as [Ls j | p a Ls j L1 j1 Ls' j' Hp _ IH | p a Ls j L1 j1 Ls' j' Hp _ IH].
  - apply chaine_0.
  - exact (chaine_S p Ls j L1 j1 Ls' j' (pasA_pas _ _ _ _ Hp) IH).
  - exact (chaine_S p Ls j L1 j1 Ls' j' (pasC_pas _ _ _ _ Hp) IH).
Qed.

Lemma chaine_chaineAC p Ls j Ls' j' : chaine p Ls j Ls' j' -> exists a, a <= p /\ chaineAC p a Ls j Ls' j'.
Proof.
  intros H. induction H as [Ls j | p Ls j L1 j1 Ls' j' Hp _ [a [Ha IH]]].
  - exists O. split; [lia | apply cAC_0].
  - destruct (pas_A_ou_C _ _ _ _ Hp) as [HA | HC].
    + exists (S a). split; [lia | exact (cAC_A p a Ls j L1 j1 Ls' j' HA IH)].
    + exists a. split; [lia | exact (cAC_C p a Ls j L1 j1 Ls' j' HC IH)].
Qed.

Lemma chaineAC_a_p p a Ls j Ls' j' : chaineAC p a Ls j Ls' j' -> a <= p.
Proof. intros H. induction H; lia. Qed.

(* p passages ordinaires dont a de regle A : le mur recoit 1^(3p), exactement 4a zeros sont consommes. *)
Theorem chaineAC_g c (Hc : offset c) p a Ls j Ls' j' : chaineAC p a Ls j Ls' j' ->
  forall W n R, 4 * a <= n ->
  retour_g W c Ls j n R -->* retour_g (W <* [1]^^(3 * p)) c Ls' j' (n - 4 * a) R.
Proof.
  intros Hch.
  induction Hch as [Ls j | p a Ls j L1 j1 Ls' j' Hp Hch IH | p a Ls j L1 j1 Ls' j' Hp Hch IH]; intros W n R Hn.
  - replace (n - 4 * 0) with n by lia. replace (3 * 0) with O by lia. cbn [lpow]. apply evstep_refl.
  - assert (H1 := passage_A_g W c Hc Ls j L1 j1 n R Hp ltac:(lia)).
    assert (H2 := IH (W <* [1;1;1]) (n - 4) R ltac:(lia)).
    eapply evstep_trans; [apply progress_evstep, H1 |].
    replace (n - 4 - 4 * a) with (n - 4 * S a) in H2 by lia.
    change (W <* [1;1;1]) with (W <* [1]^^3) in H2. rewrite ones_add in H2.
    replace (3 * p + 3) with (3 * S p) in H2 by lia. exact H2.
  - assert (H1 := passage_C_g W c Hc Ls j L1 j1 n R Hp).
    assert (H2 := IH (W <* [1;1;1]) n R Hn).
    eapply evstep_trans; [apply progress_evstep, H1 |].
    change (W <* [1;1;1]) with (W <* [1]^^3) in H2. rewrite ones_add in H2.
    replace (3 * p + 3) with (3 * S p) in H2 by lia. exact H2.
Qed.

(* ---------- 4. La loi des zeros d'un niveau, et l'hypothese qui reste ---------- *)

(* Un niveau ne avec n0 >= 8 + 4a zeros, qui fait une chaine a a passages de regle A, a encore n0 - 4a >= 8 zeros
   apres sa queue : la conclusion de LoiZeros pour ce retour. *)
Theorem loi_zeros_niveau W c (Hc : offset c) p a L0 j0 L j n0 R : chaineAC p a L0 j0 L j -> 8 + 4 * a <= n0 ->
  retour_g W c L0 j0 n0 R -->* retour_g (W <* [1]^^(3 * p)) c L j (n0 - 4 * a) R /\
  exists R', [0]^^(n0 - 4 * a) *> R = [0]^^8 *> R'.
Proof.
  intros Hch Hn. split.
  - apply (chaineAC_g c Hc p a L0 j0 L j Hch W n0 R). lia.
  - exists ([0]^^(n0 - 4 * a - 8) *> R). rewrite zeros_add. f_equal. f_equal. lia.
Qed.

(* Depuis le ruban vide : la fin de chaine est atteinte, et elle a ses huit zeros. *)
Corollary loi_zeros_chaine W c (Hc : offset c) p a L0 j0 L j n0 R : c0 -->* retour_g W c L0 j0 n0 R ->
  chaineAC p a L0 j0 L j -> 8 + 4 * a <= n0 ->
  c0 -->* retour_g (W <* [1]^^(3 * p)) c L j (n0 - 4 * a) R /\ exists R', [0]^^(n0 - 4 * a) *> R = [0]^^8 *> R'.
Proof.
  intros H0 Hch Hn. destruct (loi_zeros_niveau W c Hc p a L0 j0 L j n0 R Hch Hn) as [H1 H2]. split; [| exact H2].
  eapply evstep_trans; [exact H0 | exact H1].
Qed.

(* L'HYPOTHESE NOMMEE qui reste : tout retour mort atteint depuis le ruban vide est la fin d'une chaine de passages
   ordinaires (a passages de regle A) partie d'un retour ne, lui aussi atteint, avec n0 >= 8 + 4a zeros apres sa queue.
   Elle ne parle que du budget a la NAISSANCE du niveau : la consommation pendant le niveau est prouvee (chaineAC_g).
   Elle est un Definition de type Prop, jamais un Axiom. *)
Definition Naissance8 : Prop :=
  forall W c L j n R, c0 -->* retour_g W c L j n R -> mort1 L ->
  exists W0 L0 j0 n0 R0 p a, chaineAC p a L0 j0 L j /\ 8 + 4 * a <= n0 /\
    c0 -->* retour_g W0 c L0 j0 n0 R0 /\ W = W0 <* [1]^^(3 * p) /\ [0]^^n *> R = [0]^^(n0 - 4 * a) *> R0.

Theorem Naissance8_LoiZeros : Naissance8 -> LoiZeros.
Proof.
  intros HN W c L j n R Hr Hm.
  destruct (HN W c L j n R Hr Hm) as [W0 [L0 [j0 [n0 [R0 [p [a [_ [Hn [_ [_ E]]]]]]]]]]].
  exists ([0]^^(n0 - 4 * a - 8) *> R0). rewrite E, zeros_add. f_equal. f_equal. lia.
Qed.

(* ---------- 5. Les niveaux nes d'une remontee : le budget exact, et la course ---------- *)

(* Sous un mur neuf de p >= 1 passages ordinaires, la plongee rend le compteur de remontee avec 3p + 2 zeros
   (Budget.fond_rstack_11_plein) ; la jonction (vide L'' Ls' j') en consomme k' <= 4 (Jonction.jonction) ; le niveau ne
   fait ensuite une chaine de p2 passages dont a de regle A : a sa fin, EXACTEMENT 3p + 2 - k' - 4a zeros. *)
Theorem remontee_chaine_exact B' L'' p W' Ls' j' : 1 <= p ->
  MurK (rstack L'' (B' <* [0;0]) <* [1;1] <* [1]^^(3 * p)) W' -> vide L'' Ls' j' ->
  exists qs, forall r, exists k', k' <= 4 /\
    forall p2 a L j, chaineAC p2 a Ls' j' L j -> 4 * a + k' <= 3 * p + 2 ->
    W' <{{A}} [1;0;0] *> r -->+
    retour_g (B' <* [1;1;1] <* [1]^^(3 * p2)) 6 L j (3 * p + 2 - k' - 4 * a) (debris qs *> r).
Proof.
  intros Hp HM Hv. destruct (fond_rstack_11_plein B' L'' p W' HM) as [qs H]. exists qs. intros r.
  specialize (H r).
  destruct (jonction B' L'' Ls' j' (3 * p + 2) (debris qs *> r) Hv ltac:(lia)) as [k' [Hk' HJ]].
  exists k'. split; [exact Hk' |]. intros p2 a L j Hch Ha.
  eapply progress_evstep_trans; [exact H |].
  eapply evstep_trans; [apply progress_evstep, HJ |].
  exact (chaineAC_g 6 (or_introl eq_refl) p2 a Ls' j' L j Hch (B' <* [1;1;1]) (3 * p + 2 - k') (debris qs *> r)
    ltac:(lia)).
Qed.

(* La course, reduite a de l'arithmetique : le niveau mange a fait p passages, le niveau ne fait a passages de regle A
   avant de mourir, la jonction a pris k' <= 4 zeros ; il reste au moins huit zeros des que 4a + k' + 6 <= 3p. *)
Lemma course_remontee p a k' : k' <= 4 -> 4 * a + k' + 6 <= 3 * p ->
  8 <= 3 * p + 2 - k' - 4 * a /\ exists R' : side -> side, forall R, [0]^^(3 * p + 2 - k' - 4 * a) *> R = [0]^^8 *> R' R.
Proof.
  intros Hk Hc. split; [lia |]. exists (fun R => [0]^^(3 * p + 2 - k' - 4 * a - 8) *> R). intros R.
  rewrite zeros_add. f_equal. f_equal. lia.
Qed.

(* ---------- 6. Transmission des huit zeros aux deux autres morts ---------- *)

Lemma CtxN8_zeros n R : CtxN8 n R -> CtxN8 0 ([0]^^n *> R).
Proof.
  intros [w [Hw E]]. exists ([0]^^n ++ w). split; [exact Hw | subst R; rewrite Str_app_assoc; reflexivity].
Qed.

(* Un contexte dont la tete est un debris : la forme que rend la plongee (debris qs r). *)
Lemma CtxN8_debris_tete n qs w : CtxNW8 ([0]^^n ++ debris qs ++ w) -> CtxN8 n (debris qs *> w *> const 0).
Proof. intros H. exists (debris qs ++ w). split; [exact H | rewrite Str_app_assoc; reflexivity]. Qed.

(* Mort en vestige : la liste [1; 0] T0 fond avec sa queue (Plongee.fin_niveau_10_g, _c7_g, _c2_g) ; quatre zeros sont
   consommes et le ruban droit du debut de plongee est  1 0^5 (0 1^(3a) 0 1^c') 0^(n - 4) R  : le coeur RC_vestige. *)
Theorem mort_vestige_exact W c (Hc : offset c) n R : 4 <= n -> exists a c', vestige_de c a c' /\
  retour_g W c [1%nat; O] O n R -->+
  W <{{A}} [1] *> [0]^^5 *> ([0] ++ [1]^^(3 * a) ++ [0] ++ [1]^^c') *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct Hc as [E | [E | E]]; subst c.
  - exists 2, 7. split; [left; repeat split |].
    eapply progress_evstep_trans; [exact (fin_niveau_10_g W n R Hn) |]. fin.
  - exists 4, 2. split; [right; left; repeat split |].
    eapply progress_evstep_trans; [exact (fin_niveau_10_c7_g W n R Hn) |]. fin.
  - exists 1%nat, 6. split; [right; right; repeat split |].
    eapply progress_evstep_trans; [exact (fin_niveau_10_c2_g W n R Hn) |]. fin.
Qed.

(* Sous douze zeros (quatre consommes, huit transmis) et un contexte CtxN8 (n - 12) derriere eux, le debut de plongee a
   un ruban droit  1  suivi d'un contexte CtxN8 0 : la strate du vestige a ses huit zeros. *)
Theorem mort_vestige_ctx8 W c (Hc : offset c) n R : Atteint8 1 c [1%nat; O] O -> 12 <= n -> CtxN8 (n - 12) R ->
  exists r0, retour_g W c [1%nat; O] O n R -->+ W <{{A}} [1] *> r0 /\ CtxN8 0 r0.
Proof.
  intros HA Hn HR. destruct (mort_vestige_exact W c Hc n R ltac:(lia)) as [a [c' [Hv H]]].
  exists ([0]^^5 *> ([0] ++ [1]^^(3 * a) ++ [0] ++ [1]^^c') *> [0]^^(n - 4) *> R). split; [exact H |].
  apply CtxN8_zeros.
  assert (H8 := CtxN8_reste 5 _ (n - 4) R (RC_vestige c a c' Hv HA) ltac:(lia)).
  replace (n - 4 - 8) with (n - 12) in H8 by lia. exact (H8 HR).
Qed.

(* Mort d'une remontee au fond : compteur  0 :: S y1 :: Y'  a queue vide, m zeros puis R (m = 3p + 2 et R = debris qs r
   d'apres Budget.fond_rstack_11_plein). Plongee.bloc_vide_tete : la marque traverse le bloc vide et fond avec le bloc
   S y1 ; aucun zero consomme, le ruban droit est  1 0 0 (1^(3 S y1 + 4) blocks Y') 0^m R  : le coeur RC_remontee. *)
Theorem mort_remontee_exact B y1 Y' m R :
  B {{A}}> [0;1;1;1;1] *> blocks (O :: S y1 :: Y') *> [0]^^m *> R -->+
  B <{{A}} [1;0;0] *> ([1]^^(3 * S y1 + 4) ++ blocks Y') *> [0]^^m *> R.
Proof.
  rewrite blocks_cons, blocks_cons. replace (3 * S y1) with (S (3 * y1 + 2)) by lia.
  eapply progress_evstep_trans; [exact (bloc_vide_tete B (3 * y1 + 2) (blocks Y' *> [0]^^m *> R)) |].
  replace (S (3 * y1 + 2) + 4) with (4 + S (3 * y1 + 2)) by lia. rewrite lpow_add. fin.
Qed.

Theorem mort_remontee_ctx8 B y1 Y' m R : Remontee8 (O :: S y1 :: Y') -> 8 <= m -> CtxN8 (m - 8) R ->
  exists r0, B {{A}}> [0;1;1;1;1] *> blocks (O :: S y1 :: Y') *> [0]^^m *> R -->+ B <{{A}} [1;0;0] *> r0 /\
    CtxN8 0 r0.
Proof.
  intros HR Hm HC. exists (([1]^^(3 * S y1 + 4) ++ blocks Y') *> [0]^^m *> R). split.
  - exact (mort_remontee_exact B y1 Y' m R).
  - exact (CtxN8_reste 0 _ m R (RC_remontee y1 Y' HR) Hm HC).
Qed.

(* La remontee nee sous un mur de p >= 2 passages ordinaires, dont la liste meurt au fond : huit zeros transmis des que
   le contexte derriere les debris est de la forme CtxNW8 (0^(3p - 6) debris qs w). *)
Corollary remontee_morte_ctx8 B' y1 Y' p W' : 2 <= p -> Remontee8 (O :: S y1 :: Y') ->
  MurK (rstack (O :: S y1 :: Y') (B' <* [0;0]) <* [1;1] <* [1]^^(3 * p)) W' ->
  exists qs, forall w, CtxNW8 ([0]^^(3 * p + 2 - 8) ++ debris qs ++ w) ->
  exists r0, W' <{{A}} [1;0;0] *> (w *> const 0) -->+ B' <{{A}} [1;0;0] *> r0 /\ CtxN8 0 r0.
Proof.
  intros Hp HR HM. destruct (fond_rstack_11_plein B' (O :: S y1 :: Y') p W' HM) as [qs H]. exists qs. intros w Hw.
  destruct (mort_remontee_ctx8 B' y1 Y' (3 * p + 2) (debris qs *> w *> const 0) HR ltac:(lia)
    (CtxN8_debris_tete _ qs w Hw)) as [r0 [H1 H2]].
  exists r0. split; [| exact H2].
  eapply progress_evstep_trans; [exact (H (w *> const 0)) |]. apply progress_evstep. exact H1.
Qed.
