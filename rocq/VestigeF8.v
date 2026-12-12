(* Machine 2 : la collision avec un vestige  1^(3a) 0 1^c'  (carte F8), 11 decembre 2026 (Fable 5.1, sous-agent).

   Situation (BudgetPetit.reveil_p_10_6, banc bb6/invariant/resultats/f8-resume.md) : apres un reveil dont la liste
   meurt en  [1; 0] T0  de decalage cF, le fond laisse un vestige  V(cF) = 1^(3a) 0 1^c'  (cF = 6 : 1^6 0 1^7, a = 2,
   c' = 7 ; cF = 7 : 1^12 0 1^2, a = 4, c' = 2 ; cF = 2 : 1^3 0 1^6, a = 1, c' = 6), et apres la jonction un compteur
   c = 6 (liste L, queue Tj) se trouve a n zeros du vestige.

   Loi prouvee ici (le vestige est relu litteralement comme des chiffres, comme Collision6 pour le reliquat 1^6) :
   - n <= 3 : aucun pas de machine, la configuration EST un retour au mur de decalage c', queue T0, liste
       L ++ relecture n j a  avec  relecture 0 = [j + 2 + a], 1 = [j + 2; a], 2 = [j + 2; 0; a], 3 = [j + 2; 0; 0; a]
       (vestige_g0 .. vestige_g3, vestige_relecture) ;
   - 4 <= n <= 7 et L sans bloc vide (regle A, exactement quatre zeros lus : passage_A_exact) : retour de decalage c'
       sur le mur W 111, queue T0, liste  L ++ [j; a + 2]  (n = 4),  L ++ [j; 2; a]  (n = 5),  L ++ [j; 2; 0; a]  (n = 6),
       L ++ [j; 2; 0; 0; a]  (n = 7)  (vestige_n4 .. vestige_n7).
     Note : le resume du banc ecrit  L ++ [j; a]  pour n = 4 ; les donnees brutes (f8-vestige.json) donnent bien
     [j; a + 2] : [.., 4] pour cF = 6, [.., 6] pour cF = 7, [.., 3] pour cF = 2. C'est  0 1^6 1^(3a)  lu comme un seul bloc.
   - L quelconque ayant un passage (pas L j L2 j2), 4 <= n <= 7 : le passage lit 0 ou 4 zeros (core_g_04,
     passage_g_04) ; s'il en lit 0 le compteur reste devant le vestige a n zeros (liste L2), s'il en lit 4 la relecture
     s'applique avec le trou n - 4 (vestige_pas).
   - Famille : les listes des cas n = 4, 5, 6 (et n <= 2) sont dans PS0, et dans PM des que L <> [] ou j >= 1
     (PS0_n4 .. PM_n6) : FermetureK.fermeture_pm_complete continue. Les listes des cas n = 3 et n = 7 ont deux blocs
     vides au milieu (hors PS) : un passage ordinaire de plus (regle B, pas_n7 / pas_n7_bis) les ramene dans PS0
     (vestige_n7_suite, vestige_g3_suite), sauf  [0; 2; 0; 0; a]  (L = [], j = 0) qui plonge sur W 111
     (vestige_n7_vide) ; les deux configurations vues au banc pour n = 7 (L = [], L = [3]) sont traitees.
   - Lien avec BudgetPetit : reveil_p_10_7 et reveil_p_10_2 (memes preuves que reveil_p_10_6 pour cF = 7 et 2), puis
     reveil_p_10_vestige : apres la jonction (Jonction.jonction, k' <= 4 zeros), le compteur de liste Ls' (relation
     vide) est a  3p + 6 - k'  zeros du vestige  V(cF)  sur le mur W 111 111, pour les trois cF.

   Aucune definition validee n'est modifiee ; aucun mecanisme nouveau : regle A (Regles.coreA), relecture litterale
   (Collision6), regle B (pas_B), fin de niveau par bloc vide (Plongee.fin_niveau_bloc_vide_g). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Niveau Fond Jonction Collision6 PM FermetureK ReveilGeneral Budget BudgetPetit.

(* ---------- 0. Le vestige et sa relecture ---------- *)

(* Le vestige  1^(3a) 0 1^c'  suivi de m zeros puis d'un contexte r. *)
Definition vestige (a c' m : nat) (r : side) : side := [1]^^(3 * a) *> [0] *> [1]^^c' *> [0]^^m *> r.

(* Les chiffres lus dans  0 1^(6 + 3j) 0^g 1^(3a)  selon le trou g <= 3 (la queue c = 6 devient le chiffre j + 2). *)
Definition relecture (g j a : nat) : list nat :=
  match g with
  | 0%nat => [j + 2 + a]
  | 1%nat => [j + 2; a]
  | 2%nat => [j + 2; O; a]
  | _ => [j + 2; O; O; a]
  end.

(* ---------- 1. Relecture litterale : aucun pas de machine (comme Collision6) ---------- *)

Theorem vestige_g0 W Ls j a c' m r :
  retour_g W 6 Ls j 0 (vestige a c' m r) = retour_g W c' (Ls ++ [j + 2 + a]) 0 m r.
Proof.
  unfold retour_g, qz, vestige. rewrite blocks_app_r, blocks_cons.
  replace ([0]^^0 *> ([1]^^(3 * a) *> [0] *> [1]^^c' *> [0]^^m *> r))
    with ([1]^^(3 * a) *> [0] *> [1]^^c' *> [0]^^m *> r) by reflexivity.
  rewrite ones_merge. replace (6 + 3 * j + 3 * a) with (3 * (j + 2 + a)) by lia.
  replace (c' + 3 * 0) with c' by lia. reflexivity.
Qed.

Theorem vestige_g1 W Ls j a c' m r :
  retour_g W 6 Ls j 1 (vestige a c' m r) = retour_g W c' (Ls ++ [j + 2; a]) 0 m r.
Proof.
  unfold retour_g, qz, vestige. rewrite blocks_app_r, blocks_cons, blocks_cons.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia. replace (c' + 3 * 0) with c' by lia. reflexivity.
Qed.

Theorem vestige_g2 W Ls j a c' m r :
  retour_g W 6 Ls j 2 (vestige a c' m r) = retour_g W c' (Ls ++ [j + 2; O; a]) 0 m r.
Proof.
  unfold retour_g, qz, vestige. rewrite blocks_app_r, blocks_cons, blocks_cons, blocks_cons.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia. replace (c' + 3 * 0) with c' by lia. reflexivity.
Qed.

Theorem vestige_g3 W Ls j a c' m r :
  retour_g W 6 Ls j 3 (vestige a c' m r) = retour_g W c' (Ls ++ [j + 2; O; O; a]) 0 m r.
Proof.
  unfold retour_g, qz, vestige. rewrite blocks_app_r, blocks_cons, blocks_cons, blocks_cons, blocks_cons.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia. replace (c' + 3 * 0) with c' by lia. reflexivity.
Qed.

Theorem vestige_relecture W Ls j g (Hg : g <= 3) a c' m r :
  retour_g W 6 Ls j g (vestige a c' m r) = retour_g W c' (Ls ++ relecture g j a) 0 m r.
Proof.
  destruct g as [|[|[|[|g]]]]; [| | | | lia].
  - apply vestige_g0.
  - apply vestige_g1.
  - apply vestige_g2.
  - apply vestige_g3.
Qed.

(* ---------- 2. La regle A lit exactement quatre zeros ---------- *)

(* Un passage complet par la regle A (liste sans bloc vide) : exactement quatre zeros consommes. C'est Regles.passage_g
   avec le coeur exact ReveilGeneral.core_A_exact a la place de core_g. *)
Theorem passage_A_exact W c (Hc : offset c) Ls (H : nz Ls) j n R :
  retour_g W c Ls j (4 + n) R -->+ retour_g (W <* [1;1;1]) c (Ls ++ [j]) 0 n R.
Proof.
  destruct (offset_pos c Hc) as [c' Ec]. unfold retour_g at 1. unfold qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape Ls (c' + 3 * j) ([0]^^(4 + n) *> R) (nz_headok _ H)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (qz c j (4 + n) R).
  replace (W <* [0;0;1;1;1]) with (W <* [0;1;1;1] <* [0]) by reflexivity.
  fol (core_A_exact c Hc Ls H j n R (W <* [0;1;1;1])). rewrite retour_g_eq. fin.
Qed.

(* ---------- 3. La loi du banc : n = 4, 5, 6, 7, liste sans bloc vide ---------- *)

Theorem vestige_n4 W L (HL : nz L) j a c' m r :
  retour_g W 6 L j 4 (vestige a c' m r) -->+ retour_g (W <* [1;1;1]) c' (L ++ [j; a + 2]) 0 m r.
Proof.
  eapply progress_evstep_trans; [apply (passage_A_exact W 6 ltac:(offset_6) L HL j 0) |].
  rewrite vestige_g0, <- app_assoc. cbn [app]. replace (0 + 2 + a) with (a + 2) by lia. apply evstep_refl.
Qed.

Theorem vestige_n5 W L (HL : nz L) j a c' m r :
  retour_g W 6 L j 5 (vestige a c' m r) -->+ retour_g (W <* [1;1;1]) c' (L ++ [j; 2; a]) 0 m r.
Proof.
  eapply progress_evstep_trans; [apply (passage_A_exact W 6 ltac:(offset_6) L HL j 1) |].
  rewrite vestige_g1, <- app_assoc. cbn [app]. replace (0 + 2) with 2 by lia. apply evstep_refl.
Qed.

Theorem vestige_n6 W L (HL : nz L) j a c' m r :
  retour_g W 6 L j 6 (vestige a c' m r) -->+ retour_g (W <* [1;1;1]) c' (L ++ [j; 2; O; a]) 0 m r.
Proof.
  eapply progress_evstep_trans; [apply (passage_A_exact W 6 ltac:(offset_6) L HL j 2) |].
  rewrite vestige_g2, <- app_assoc. cbn [app]. replace (0 + 2) with 2 by lia. apply evstep_refl.
Qed.

Theorem vestige_n7 W L (HL : nz L) j a c' m r :
  retour_g W 6 L j 7 (vestige a c' m r) -->+ retour_g (W <* [1;1;1]) c' (L ++ [j; 2; O; O; a]) 0 m r.
Proof.
  eapply progress_evstep_trans; [apply (passage_A_exact W 6 ltac:(offset_6) L HL j 3) |].
  rewrite vestige_g3, <- app_assoc. cbn [app]. replace (0 + 2) with 2 by lia. apply evstep_refl.
Qed.

(* ---------- 4. Liste quelconque ayant un passage : 0 ou 4 zeros lus ---------- *)

(* Regles.core_g avec le compte exact : la regle A (au fond de la recursion B) lit quatre zeros, les regles C aucun. *)
Theorem core_g_04 c (Hc : offset c) Ls j Ls' j' : pas Ls j Ls' j' -> forall n R, 4 <= n ->
  exists k, (k = O \/ k = 4) /\ forall V,
  V <* [0] {{A}}> blocks Ls *> qz c j n R -->* V <{{A}} [1;1;1;1] *> blocks Ls' *> qz c j' (n - k) R.
Proof.
  intros Hp. induction Hp as [Ls j H | P m X j X' j' H Hsub IH | P a j H | P a b Y j H]; intros n R Hn.
  - exists 4. split; [right; reflexivity |]. intros V. rewrite (qz_4 c j n R Hn).
    fol (coreA V Ls H c Hc j). rewrite blocks_app_r, blocks_cons. unfold qz. fin.
  - destruct (IH n R Hn) as [k [Hk Hs]]. exists k. split; [exact Hk |]. intros V.
    apply coreB_g; [assumption | exact Hs].
  - exists O. split; [left; reflexivity |]. intros V. rewrite blocks_app_r, !blocks_cons. unfold qz.
    fol (sweepC V P H a (c + 3 * j)). unfold qz.
    replace (3 * a + 6 + (c + 3 * j)) with (c + 3 * (S a + 1 + j)) by lia.
    replace (n - O) with n by lia. fin.
  - exists O. split; [left; reflexivity |]. intros V. rewrite blocks_app_r, !blocks_cons.
    fol (sweepC V P H a (3 * S b)). rewrite blocks_app_r, blocks_cons.
    replace (3 * a + 6 + 3 * S b) with (3 * (S a + 1 + S b)) by lia.
    replace (n - O) with n by lia. fin.
Qed.

Theorem passage_g_04 W c (Hc : offset c) Ls j Ls' j' n R : pas Ls j Ls' j' -> 4 <= n ->
  exists k, (k = O \/ k = 4) /\ retour_g W c Ls j n R -->+ retour_g (W <* [1;1;1]) c Ls' j' (n - k) R.
Proof.
  intros Hp Hn. destruct (core_g_04 c Hc Ls j Ls' j' Hp n R Hn) as [k [Hk Hc']].
  exists k. split; [exact Hk |].
  destruct (offset_pos c Hc) as [c' Ec]. unfold retour_g at 1. unfold qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape Ls (c' + 3 * j) ([0]^^n *> R) (pas_headok _ _ _ _ Hp)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (qz c j n R).
  replace (W <* [0;0;1;1;1]) with (W <* [0;1;1;1] <* [0]) by reflexivity.
  fol (Hc' (W <* [0;1;1;1])). rewrite retour_g_eq. fin.
Qed.

(* Compteur c = 6 de liste quelconque L (ayant un passage) a n zeros du vestige, 4 <= n <= 7 : apres le passage, ou bien
   le compteur est toujours devant le vestige a n zeros (liste L2, queue Tj2 : aucun zero lu), ou bien la relecture
   s'applique avec le trou n - 4 (quatre zeros lus). *)
Theorem vestige_pas W L j L2 j2 (Hp : pas L j L2 j2) n (Hn : 4 <= n) (Hn7 : n <= 7) a c' m r :
  retour_g W 6 L j n (vestige a c' m r) -->+ retour_g (W <* [1;1;1]) 6 L2 j2 n (vestige a c' m r)
  \/ retour_g W 6 L j n (vestige a c' m r) -->+ retour_g (W <* [1;1;1]) c' (L2 ++ relecture (n - 4) j2 a) 0 m r.
Proof.
  destruct (passage_g_04 W 6 ltac:(offset_6) L j L2 j2 n (vestige a c' m r) Hp Hn) as [k [[E | E] H]]; subst k.
  - left. replace (n - 0) with n in H by lia. exact H.
  - right. rewrite (vestige_relecture _ _ _ (n - 4) ltac:(lia)) in H. exact H.
Qed.

(* ---------- 5. Famille PM des listes relues ---------- *)

Lemma PS_app_nz P Z : nz P -> PS Z -> PS (P ++ Z).
Proof.
  induction P as [|p P IH]; intros HP HZ; [exact HZ |].
  apply nz_cons in HP as [Hp HP]. cbn. apply PS_cons; [exact Hp | apply IH; assumption].
Qed.

Lemma PS0_cons_j j Z : PS Z -> PS0 (j :: Z).
Proof. intros HZ. destruct j as [|j]; [right; exists Z; auto | left; apply PS_cons; [lia | exact HZ]]. Qed.

(* Un chiffre j (eventuellement nul) puis une liste de PS, derriere un prefixe sans bloc vide : dans PS des que le
   prefixe n'est pas vide ou j >= 1 (sinon bloc vide en tete). *)
Lemma PS_app_j L j Z : nz L -> PS Z -> (L <> [] \/ 1 <= j) -> PS (L ++ j :: Z).
Proof.
  intros HL HZ Hc. destruct j as [|j].
  - apply PS_intro; [exact HL | apply PR_sub, HZ |]. intros _. destruct Hc as [Hc | Hc]; [exact Hc | lia].
  - apply PS_app_nz; [exact HL |]. apply PS_cons; [lia | exact HZ].
Qed.

Lemma PS_a2 a : PS [a + 2].
Proof. apply PS_nz, nz_single. lia. Qed.

Lemma PS_2a a : 1 <= a -> PS [2; a].
Proof. intros Ha. apply PS_nz. apply nz_cons. split; [lia | apply nz_single, Ha]. Qed.

Lemma PS_20a a : 1 <= a -> PS [2; O; a].
Proof.
  intros Ha. change [2; O; a] with ([2] ++ O :: [a]).
  apply PS_intro; [apply nz_single; lia | apply PR_sub, PS_nz, nz_single, Ha | discriminate].
Qed.

Lemma PS_11a0 a : 1 <= a -> PS [1%nat; 1%nat; a; O].
Proof.
  intros Ha. change [1%nat; 1%nat; a; O] with ([1%nat; 1%nat; a] ++ O :: []).
  apply PS_intro; [| apply PR_sub, PS_nil | discriminate].
  repeat (apply nz_cons; split; [lia |]); constructor.
Qed.

Lemma PS_1111a0 a : 1 <= a -> PS [1%nat; 1%nat; 1%nat; 1%nat; a; O].
Proof.
  intros Ha. change [1%nat; 1%nat; 1%nat; 1%nat; a; O] with ([1%nat; 1%nat; 1%nat; 1%nat; a] ++ O :: []).
  apply PS_intro; [| apply PR_sub, PS_nil | discriminate].
  repeat (apply nz_cons; split; [lia |]); constructor.
Qed.

(* n = 4 : L ++ [j; a + 2]. *)
Lemma PS0_n4 L j a : nz L -> PS0 (L ++ [j; a + 2]).
Proof. intros HL. apply PS0_app; [exact HL | apply PS0_cons_j, PS_a2]. Qed.

Lemma PM_n4 L j a : nz L -> (L <> [] \/ 1 <= j) -> PM (L ++ [j; a + 2]) 0.
Proof. intros HL Hc. unfold PM. apply PS_app_j; [exact HL | apply PS_a2 | exact Hc]. Qed.

(* n = 5 : L ++ [j; 2; a]. *)
Lemma PS0_n5 L j a : nz L -> 1 <= a -> PS0 (L ++ [j; 2; a]).
Proof. intros HL Ha. apply PS0_app; [exact HL | apply PS0_cons_j, PS_2a, Ha]. Qed.

Lemma PM_n5 L j a : nz L -> 1 <= a -> (L <> [] \/ 1 <= j) -> PM (L ++ [j; 2; a]) 0.
Proof. intros HL Ha Hc. unfold PM. apply PS_app_j; [exact HL | apply PS_2a, Ha | exact Hc]. Qed.

(* n = 6 : L ++ [j; 2; 0; a]. *)
Lemma PS0_n6 L j a : nz L -> 1 <= a -> PS0 (L ++ [j; 2; O; a]).
Proof. intros HL Ha. apply PS0_app; [exact HL | apply PS0_cons_j, PS_20a, Ha]. Qed.

Lemma PM_n6 L j a : nz L -> 1 <= a -> (L <> [] \/ 1 <= j) -> PM (L ++ [j; 2; O; a]) 0.
Proof. intros HL Ha Hc. unfold PM. apply PS_app_j; [exact HL | apply PS_20a, Ha | exact Hc]. Qed.

(* Trous g <= 2 de la relecture directe : L ++ [j + 2 + a], L ++ [j + 2; a] (sans bloc vide), L ++ [j + 2; 0; a]. *)
Lemma PM_g0 L j a : nz L -> PM (L ++ [j + 2 + a]) 0.
Proof. intros HL. unfold PM. apply PS_nz, nz_app. split; [exact HL | apply nz_single; lia]. Qed.

Lemma PM_g1 L j a : nz L -> 1 <= a -> PM (L ++ [j + 2; a]) 0.
Proof.
  intros HL Ha. unfold PM. apply PS_nz, nz_app. split; [exact HL |].
  apply nz_cons. split; [lia | apply nz_single, Ha].
Qed.

Lemma PM_g2 L j a : nz L -> 1 <= a -> PM (L ++ [j + 2; O; a]) 0.
Proof.
  intros HL Ha. unfold PM. change (L ++ [j + 2; O; a]) with (L ++ [j + 2] ++ O :: [a]). rewrite app_assoc.
  apply PS_intro; [apply nz_app; split; [exact HL | apply nz_single; lia] | apply PR_sub, PS_nz, nz_single, Ha |].
  intros _. destruct L; discriminate.
Qed.

(* ---------- 6. Les listes a deux blocs vides au milieu (n = 7, trou 3) : un passage de plus ---------- *)

(* P 2 0 0 a  T0  ->  P 0 1 1 a 0  T0  (regle B, m = 0 : la sous-liste 0 a devient 1 a puis regle A). *)
Lemma pas_n7 P a : nz P -> 1 <= a -> pas (P ++ [2; O; O; a]) 0 (P ++ [O; 1%nat; 1%nat; a; O]) 0.
Proof.
  intros HP Ha.
  change (P ++ [2; O; O; a]) with (P ++ S (S 0) :: O :: [O; a]).
  change (P ++ [O; 1%nat; 1%nat; a; O]) with (P ++ O :: 1%nat :: [1%nat; a; O]).
  apply pas_B; [exact HP |]. cbn [bump fst snd].
  change [1%nat; a; O] with ([1%nat; a] ++ [O]). apply pas_A.
  apply nz_cons. split; [lia | apply nz_single, Ha].
Qed.

(* P (l + 2) 0 2 0 0 a  T0  ->  P l 1 1 1 1 a 0  T0  (regle B dont la sous-liste 3 0 0 a passe par pas_n7). *)
Lemma pas_n7_bis P l a : nz P -> 1 <= a ->
  pas (P ++ [S (S l); O; 2; O; O; a]) 0 (P ++ [l; 1%nat; 1%nat; 1%nat; 1%nat; a; O]) 0.
Proof.
  intros HP Ha.
  change (P ++ [S (S l); O; 2; O; O; a]) with (P ++ S (S l) :: O :: [2; O; O; a]).
  change (P ++ [l; 1%nat; 1%nat; 1%nat; 1%nat; a; O]) with (P ++ l :: 1%nat :: [1%nat; 1%nat; 1%nat; a; O]).
  apply pas_B; [exact HP |]. cbn [bump fst snd].
  change [3; O; O; a] with (@nil nat ++ S (S 1) :: O :: [O; a]).
  change [1%nat; 1%nat; 1%nat; a; O] with (@nil nat ++ 1%nat :: 1%nat :: [1%nat; a; O]).
  apply pas_B; [constructor |]. cbn [bump fst snd].
  change [1%nat; a; O] with ([1%nat; a] ++ [O]). apply pas_A.
  apply nz_cons. split; [lia | apply nz_single, Ha].
Qed.

(* n = 7, j >= 1 : la liste  L ++ [j; 2; 0; 0; a]  fait un passage ordinaire et revient dans PM. *)
Theorem vestige_n7_suite W L (HL : nz L) j (Hj : 1 <= j) a (Ha : 1 <= a) c' (Hc : offset c') m (Hm : 4 <= m) r :
  exists k, k <= 4 /\
    retour_g W 6 L j 7 (vestige a c' m r) -->+
    retour_g (W <* [1;1;1] <* [1;1;1]) c' (L ++ [j; O; 1%nat; 1%nat; a; O]) 0 (m - k) r
    /\ PM (L ++ [j; O; 1%nat; 1%nat; a; O]) 0.
Proof.
  assert (HLj : nz (L ++ [j])) by (apply nz_app; split; [exact HL | apply nz_single, Hj]).
  assert (Hp : pas (L ++ [j; 2; O; O; a]) 0 (L ++ [j; O; 1%nat; 1%nat; a; O]) 0).
  { change (L ++ [j; 2; O; O; a]) with (L ++ [j] ++ [2; O; O; a]).
    change (L ++ [j; O; 1%nat; 1%nat; a; O]) with (L ++ [j] ++ [O; 1%nat; 1%nat; a; O]).
    rewrite !app_assoc. apply pas_n7; assumption. }
  destruct (passage_g (W <* [1;1;1]) c' Hc _ 0 _ 0 m r Hp Hm) as [k [Hk H2]].
  exists k. split; [exact Hk |]. split.
  - eapply progress_evstep_trans; [apply (vestige_n7 W L HL j a c' m r) |]. apply progress_evstep. exact H2.
  - unfold PM. change (L ++ [j; O; 1%nat; 1%nat; a; O]) with (L ++ [j] ++ O :: [1%nat; 1%nat; a; O]). rewrite app_assoc.
    apply PS_intro; [exact HLj | apply PR_sub, PS_11a0, Ha |]. intros _. destruct L; discriminate.
Qed.

(* Trou 3 (relecture directe) :  L (j + 2) 0 0 a  T0  ->  L j 1 1 a 0  T0  (regle B, m = j). *)
Lemma pas_g3 L j a : nz L -> 1 <= a -> pas (L ++ [j + 2; O; O; a]) 0 (L ++ [j; 1%nat; 1%nat; a; O]) 0.
Proof.
  intros HL Ha. replace (j + 2) with (S (S j)) by lia.
  change (L ++ [S (S j); O; O; a]) with (L ++ S (S j) :: O :: [O; a]).
  change (L ++ [j; 1%nat; 1%nat; a; O]) with (L ++ j :: 1%nat :: [1%nat; a; O]).
  apply pas_B; [exact HL |]. cbn [bump fst snd].
  change [1%nat; a; O] with ([1%nat; a] ++ [O]). apply pas_A.
  apply nz_cons. split; [lia | apply nz_single, Ha].
Qed.

Theorem vestige_g3_suite W L (HL : nz L) j a (Ha : 1 <= a) c' (Hc : offset c') m (Hm : 4 <= m) r :
  exists k, k <= 4 /\
    retour_g W 6 L j 3 (vestige a c' m r) -->+
    retour_g (W <* [1;1;1]) c' (L ++ [j; 1%nat; 1%nat; a; O]) 0 (m - k) r
    /\ PS0 (L ++ [j; 1%nat; 1%nat; a; O]) /\ ((L <> [] \/ 1 <= j) -> PM (L ++ [j; 1%nat; 1%nat; a; O]) 0).
Proof.
  destruct (passage_g W c' Hc _ 0 _ 0 m r (pas_g3 L j a HL Ha) Hm) as [k [Hk H2]].
  exists k. split; [exact Hk |]. split; [rewrite vestige_g3; exact H2 |]. split.
  - apply PS0_app; [exact HL | apply PS0_cons_j, PS_11a0, Ha].
  - intros Hc'. unfold PM. apply PS_app_j; [exact HL | apply PS_11a0, Ha | exact Hc'].
Qed.

(* n = 7, j = 0, L = [] (vu au banc, couche L' = [2]) : la liste  [0; 2; 0; 0; a]  a un bloc vide en tete : plongee sur W 111. *)
Theorem vestige_n7_vide W a (Ha : 1 <= a) c' (Hc : offset c') m r :
  exists K, retour_g W 6 [] 0 7 (vestige a c' m r) -->+ K /\ plongee_depuis (W <* [1;1;1]) K.
Proof.
  destruct (fin_niveau_bloc_vide_g (W <* [1;1;1]) c' Hc [2; O; O; a] 0 m r ltac:(cbn; lia)) as [R' [_ H]].
  exists (W <* [1;1;1] <{{A}} [1;0;0;1;1;1;1] *> [1] *> R'). split.
  - eapply progress_evstep_trans; [apply (vestige_n7 W [] ltac:(constructor) 0 a c' m r) |].
    apply progress_evstep. exact H.
  - exists ([0;0;1;1;1;1] *> [1] *> R'). reflexivity.
Qed.

(* n = 7, j = 0, L se terminant par un chiffre >= 2 : regle B (pas_n7_bis), retour dans PS0 sur W 111 111. *)
Theorem vestige_n7_bis W L' (HL : nz L') l a (Ha : 1 <= a) c' (Hc : offset c') m (Hm : 4 <= m) r :
  exists k, k <= 4 /\
    retour_g W 6 (L' ++ [S (S l)]) 0 7 (vestige a c' m r) -->+
    retour_g (W <* [1;1;1] <* [1;1;1]) c' (L' ++ [l; 1%nat; 1%nat; 1%nat; 1%nat; a; O]) 0 (m - k) r
    /\ PS0 (L' ++ [l; 1%nat; 1%nat; 1%nat; 1%nat; a; O]).
Proof.
  assert (HL2 : nz (L' ++ [S (S l)])) by (apply nz_app; split; [exact HL | apply nz_single; lia]).
  destruct (passage_g (W <* [1;1;1]) c' Hc _ 0 _ 0 m r (pas_n7_bis L' l a HL Ha) Hm) as [k [Hk H2]].
  exists k. split; [exact Hk |]. split.
  - eapply progress_evstep_trans; [apply (vestige_n7 W (L' ++ [S (S l)]) HL2 0 a c' m r) |]. apply progress_evstep.
    rewrite <- app_assoc. cbn [app]. exact H2.
  - apply PS0_app; [exact HL | apply PS0_cons_j, PS_1111a0, Ha].
Qed.

(* Le second cas vu au banc (couche L' = [3; 2], liste [3] devant le vestige) : [3; 0; 2; 0; 0; a] -> [1; 1; 1; 1; 1; a; 0] T0,
   dans PM (c'est  [1; 1; 1; 1; 1; 2; 0]  pour cF = 6 et  [1; 1; 1; 1; 1; 4; 0]  pour cF = 7, comme au banc). *)
Corollary vestige_n7_3 W a (Ha : 1 <= a) c' (Hc : offset c') m (Hm : 4 <= m) r :
  exists k, k <= 4 /\
    retour_g W 6 [3] 0 7 (vestige a c' m r) -->+
    retour_g (W <* [1;1;1] <* [1;1;1]) c' [1%nat; 1%nat; 1%nat; 1%nat; 1%nat; a; O] 0 (m - k) r
    /\ PM [1%nat; 1%nat; 1%nat; 1%nat; 1%nat; a; O] 0.
Proof.
  destruct (vestige_n7_bis W [] ltac:(constructor) 1 a Ha c' Hc m Hm r) as [k [Hk [H _]]].
  exists k. split; [exact Hk |]. split; [exact H |].
  unfold PM. change [1%nat; 1%nat; 1%nat; 1%nat; 1%nat; a; O] with (1%nat :: [1%nat; 1%nat; 1%nat; 1%nat; a; O]).
  apply PS_cons; [lia | apply PS_1111a0, Ha].
Qed.

(* ---------- 7. Le lien avec BudgetPetit : le compteur arrive devant le vestige ---------- *)

(* Les deux autres decalages de la liste morte [1; 0] T0 (memes preuves que BudgetPetit.reveil_p_10_6). *)
Theorem reveil_p_10_7 W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 p n r :
  pas F' 0 F1 0 -> chaine p F1 0 [1%nat; O] O -> 8 + 4 * p <= n ->
  exists k, k <= 8 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^7 *> [0]^^n *> r) -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L' j' g) *> [0]^^(3 * p + 6) *>
      [1]^^12 *> [0] *> [1]^^2 *> [0]^^(n - k) *> r.
Proof.
  intros Hp Hch Hn.
  destruct (reveil_chaine W g Hg L j L' j' Hc F' F1 7 ltac:(offset_7) p [1%nat; O] O n r Hp Hch ltac:(lia))
    as [k [Hk H1]].
  exists (k + 4). split; [lia |].
  eapply progress_evstep_trans; [apply H1 |]. apply progress_evstep.
  eapply progress_evstep_trans; [apply (fin_niveau_10_c7_g _ (n - k) r ltac:(lia)) |]. apply progress_evstep.
  replace (n - k - 4) with (n - (k + 4)) by lia.
  replace (3 * p + 6) with (3 * p + 2 + 4) by lia. rewrite <- (zeros_add (3 * p + 2) 4).
  apply (fond_plein_exact (W <* [1;1;1]) (liste_reveil_6 L' j' g) p
    ([0]^^4 *> [1]^^12 *> [0] *> [1]^^2 *> [0]^^(n - (k + 4)) *> r)).
Qed.

Theorem reveil_p_10_2 W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 p n r :
  pas F' 0 F1 0 -> chaine p F1 0 [1%nat; O] O -> 8 + 4 * p <= n ->
  exists k, k <= 8 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^2 *> [0]^^n *> r) -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L' j' g) *> [0]^^(3 * p + 6) *>
      [1]^^3 *> [0] *> [1]^^6 *> [0]^^(n - k) *> r.
Proof.
  intros Hp Hch Hn.
  destruct (reveil_chaine W g Hg L j L' j' Hc F' F1 2 ltac:(right; right; reflexivity) p [1%nat; O] O n r Hp Hch
    ltac:(lia)) as [k [Hk H1]].
  exists (k + 4). split; [lia |].
  eapply progress_evstep_trans; [apply H1 |]. apply progress_evstep.
  eapply progress_evstep_trans; [apply (fin_niveau_10_c2_g _ (n - k) r ltac:(lia)) |]. apply progress_evstep.
  replace (n - k - 4) with (n - (k + 4)) by lia.
  replace (3 * p + 6) with (3 * p + 2 + 4) by lia. rewrite <- (zeros_add (3 * p + 2) 4).
  apply (fond_plein_exact (W <* [1;1;1]) (liste_reveil_6 L' j' g) p
    ([0]^^4 *> [1]^^3 *> [0] *> [1]^^6 *> [0]^^(n - (k + 4)) *> r)).
Qed.

(* Le vestige V(cF) : a et c' selon le decalage cF de la liste morte. *)
Definition vestige_de (cF a c' : nat) : Prop :=
  (cF = 6 /\ a = 2 /\ c' = 7) \/ (cF = 7 /\ a = 4 /\ c' = 2) \/ (cF = 2 /\ a = 1%nat /\ c' = 6).

Lemma vestige_de_a cF a c' : vestige_de cF a c' -> 1 <= a.
Proof. intros [[_ [E _]] | [[_ [E _]] | [_ [E _]]]]; lia. Qed.

Lemma vestige_de_c' cF a c' : vestige_de cF a c' -> offset c'.
Proof. intros [[_ [_ E]] | [[_ [_ E]] | [_ [_ E]]]]; subst c'; [offset_7 | right; right; reflexivity | offset_6]. Qed.

(* Apres le reveil (c = 6, trou g), la mort en [1; 0] T0 de decalage cF, le fond exact et le premier pas de la jonction
   (Jonction.jonction, k' <= 4 zeros, liste Ls' donnee par la relation vide) : le compteur de remontee, decalage 6, liste
   Ls', queue Tj'', est a  3p + 6 - k'  zeros du vestige V(cF) sur le mur W 111 111. Pour p = 0 : de 2 a 6 zeros. *)
Theorem reveil_p_10_vestige W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 cF a c' (Hv : vestige_de cF a c')
  p n r Ls' j'' :
  pas F' 0 F1 0 -> chaine p F1 0 [1%nat; O] O -> 8 + 4 * p <= n -> vide (liste_reveil_6 L' j' g) Ls' j'' ->
  exists k k', k <= 8 + 4 * p /\ k' <= 4 /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
    retour_g (W <* [1;1;1] <* [1;1;1]) 6 Ls' j'' (3 * p + 6 - k') (vestige a c' (n - k) r).
Proof.
  intros Hp Hch Hn Hvide.
  assert (H1 : exists k, k <= 8 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L' j' g) *> [0]^^(3 * p + 6) *> vestige a c' (n - k) r).
  { destruct Hv as [[E1 [E2 E3]] | [[E1 [E2 E3]] | [E1 [E2 E3]]]]; subst cF a c'; unfold vestige; cbn [Nat.mul].
    - exact (reveil_p_10_6 W g Hg L j L' j' Hc F' F1 p n r Hp Hch Hn).
    - exact (reveil_p_10_7 W g Hg L j L' j' Hc F' F1 p n r Hp Hch Hn).
    - exact (reveil_p_10_2 W g Hg L j L' j' Hc F' F1 p n r Hp Hch Hn). }
  destruct H1 as [k [Hk H1]].
  destruct (jonction (W <* [1;1;1]) (liste_reveil_6 L' j' g) Ls' j'' (3 * p + 6) (vestige a c' (n - k) r) Hvide
    ltac:(lia)) as [k' [Hk' H2]].
  exists k, k'. split; [exact Hk |]. split; [exact Hk' |].
  eapply progress_evstep_trans; [apply H1 |]. apply progress_evstep. exact H2.
Qed.

(* ---------- 8. La suite pour une liste sans bloc vide, de 0 a 6 zeros devant le vestige ---------- *)

(* Depuis un compteur c = 6 de liste L sans bloc vide, a n <= 6 zeros du vestige (a >= 1, c' un decalage, m >= 4 zeros
   derriere le vestige) : la machine atteint un retour au mur de decalage c', queue T0, liste dans PS0, sur W ou W 111,
   en lisant au plus 4 zeros derriere le vestige. Les cas n <= 2 sont des relectures sans pas de machine. *)
Theorem vestige_suite W L (HL : nz L) j n (Hn : n <= 6) a (Ha : 1 <= a) c' (Hc : offset c') m (Hm : 4 <= m) r :
  exists W' Ls2 k, MurK W W' /\ k <= 4 /\ PS0 Ls2 /\
    retour_g W 6 L j n (vestige a c' m r) -->* retour_g W' c' Ls2 0 (m - k) r.
Proof.
  destruct n as [|[|[|[|[|[|[|n]]]]]]]; [| | | | | | | lia].
  - exists W, (L ++ [j + 2 + a]), O. split; [apply MurK_refl |]. split; [lia |].
    split; [left; apply PM_g0, HL |]. rewrite vestige_g0, Nat.sub_0_r. apply evstep_refl.
  - exists W, (L ++ [j + 2; a]), O. split; [apply MurK_refl |]. split; [lia |].
    split; [left; apply PM_g1; assumption |]. rewrite vestige_g1, Nat.sub_0_r. apply evstep_refl.
  - exists W, (L ++ [j + 2; O; a]), O. split; [apply MurK_refl |]. split; [lia |].
    split; [left; apply PM_g2; assumption |]. rewrite vestige_g2, Nat.sub_0_r. apply evstep_refl.
  - destruct (vestige_g3_suite W L HL j a Ha c' Hc m Hm r) as [k [Hk [H [HPS _]]]].
    exists (W <* [1;1;1]), (L ++ [j; 1%nat; 1%nat; a; O]), k. split; [apply MurK_111, MurK_refl |]. split; [exact Hk |].
    split; [exact HPS | apply progress_evstep, H].
  - exists (W <* [1;1;1]), (L ++ [j; a + 2]), O. split; [apply MurK_111, MurK_refl |]. split; [lia |].
    split; [apply PS0_n4, HL |]. rewrite Nat.sub_0_r. apply progress_evstep, vestige_n4, HL.
  - exists (W <* [1;1;1]), (L ++ [j; 2; a]), O. split; [apply MurK_111, MurK_refl |]. split; [lia |].
    split; [apply PS0_n5; assumption |]. rewrite Nat.sub_0_r. apply progress_evstep, vestige_n5, HL.
  - exists (W <* [1;1;1]), (L ++ [j; 2; O; a]), O. split; [apply MurK_111, MurK_refl |]. split; [lia |].
    split; [apply PS0_n6; assumption |]. rewrite Nat.sub_0_r. apply progress_evstep, vestige_n6, HL.
Qed.
