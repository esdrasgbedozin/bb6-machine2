(* Machine 2 : les anciens enonces retrouves comme cas particuliers de la reformulation par la valeur k de la
   marque (session 4 de PLAN_K.md, 9 decembre 2026).

   Chaque enonce ancien (F19.v, F19Vide.v, F1010.v, FermeturePM.v, Table11.v) est reecrit ici sous un nouveau nom
   (suffixe _k) avec EXACTEMENT le type de l'ancien, et prouve a partir des theoremes generaux de DefsK.v,
   FermetureK.v et PlongeeK.v (passage_k, pont_k_*, fusion_10_k_*, fermeture_pm_complete, plongee_pieces), sans
   utiliser l'ancienne preuve ni l'ancien lemme. Les briques elementaires anciennes restent permises : pas, pas_A,
   pas_B, ps_pas, tete10_cas, offset_pos, bloc_vide_tete (Plongee.v), plongee_evstep, fin_niveau_bloc_vide_g.
   Les anciens fichiers sont importes pour leurs DEFINITIONS seulement (mur_k, mur1010, PM2, reste_pm3, reste_pm,
   table11) ; la verification mecanique est faite par  Print Opaque Dependencies  (voir README.md).

   Ce qui n'est PAS derivable des theoremes generaux, et pourquoi (dit ici plutot que force) :
   - Les dix lemmes de Table11.v qui passent par un passage ordinaire (t10200_6 a t10404_2) donnent dans Table11.v le
     ruban exact avec  0^(n - 4)  : exactement quatre zeros lus. Les theoremes generaux (passage_k, issu de
     Regles.core_g) ne donnent le nombre de zeros consommes que par une borne  k' <= 4  (existentiel). On prouve donc
     ici la forme  exists k', k' <= 4 /\ ... 0^(n - k')  avec le MEME ruban que Table11.v a gauche de ces zeros. Le
     seul lemme sans passage, t1020_6 (fusion puis pont_k_vide), est retrouve exactement.
   - Les comptes de pas (33 pas pour fusion_10, 28 pour pont_1010, 207 a 337 pour Table11) ne sont pas des enonces
     Rocq de l'ancien developpement non plus (tout est en -->+ ou en -->* , sans compte) : rien a retrouver.
   - F19.fusion_10_vide (etape intermediaire : la marque fusionnee avec la queue, avant le balayage) n'est pas une
     consequence des enonces generaux, qui vont jusqu'au debut de plongee ; elle est redonnee ci-dessous directement
     par fusion_10_k (m = 0), ce qui est la meme preuve que l'ancienne, un cran plus general. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 Plongee Niveau PM F19 F19Vide F1010 FermeturePM Table11
  DefsK FermetureK PlongeeK.

Ltac offc := unfold offset; auto.

(* ====================================================================================================
   1. F19.v : "1 0" en tete avec X' ayant un passage
   ==================================================================================================== *)

(* F19.F19_passage : fusion_10_k_passage avec m = 0 (mur_k 0 W = W 111). *)
Theorem F19_passage_k W c (Hc : offset c) x X' j L1 j1 n R : pas X' j L1 j1 -> 4 <= n ->
  exists k', k' <= 4 /\
  retour_g W c (1%nat :: O :: x :: X') j n R -->+ retour_g (mur_k (S x) (W <* [1;1;1])) c L1 j1 (n - k') R.
Proof.
  intros Hp Hn. destruct (fusion_10_k_passage W 0 c Hc x X' j L1 j1 n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. rewrite retour_k_1, mur_k_0 in H. exact H.
Qed.

(* F19.F19_pm : le precedent avec ps_pas (PM.v). *)
Corollary F19_pm_k W c (Hc : offset c) x X' j n R : PS X' -> ~ tete10 X' -> 4 <= n ->
  exists k' L1 j1, k' <= 4 /\
  retour_g W c (1%nat :: O :: x :: X') j n R -->+ retour_g (mur_k (S x) (W <* [1;1;1])) c L1 j1 (n - k') R /\
  PS0 L1.
Proof.
  intros HX Ht Hn. destruct (ps_pas X' HX Ht j) as [L1 [j1 [Hp HL1]]].
  destruct (F19_passage_k W c Hc x X' j L1 j1 n R Hp Hn) as [k' [Hk H]].
  exists k', L1, j1. auto.
Qed.

(* ====================================================================================================
   2. F19Vide.v : la liste [1; 0] avec toute queue j
   ==================================================================================================== *)

(* F19.fusion_10_vide : fusion_10_k avec m = 0 (etape intermediaire, voir l'en-tete). *)
Theorem fusion_10_vide_k W c j n R :
  retour_g W c [1%nat; O] j n R -->+ W <* [1;1;1] {{A}}> [0] *> [1]^^(7 + (c + 3 * j)) *> [0]^^n *> R.
Proof.
  rewrite <- (retour_k_1 W c _ j n R). unfold retour_k, qz. rewrite blocks_cons, blocks_0. cbn [blocks].
  replace (3 * 1) with 3 by lia. cbn [lpow].
  replace ([0] *> ([1] ++ [1] ++ [1] ++ []) *> [0] *> [] *> [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0;1;1;1;0;0] *> [1]^^(c + 3 * j) *> [0]^^n *> R) by reflexivity.
  rewrite (lpow_add _ 7 (c + 3 * j) [1]), Str_app_assoc. rewrite <- mur_k_0.
  apply (fusion_10_k 0 W ([1]^^(c + 3 * j) *> [0]^^n *> R)).
Qed.

(* F19Vide.fin_niveau_10_j_g : fusion_10_k_vide avec m = 0. *)
Theorem fin_niveau_10_j_g_k W c (Hc : offset c) j n R : 4 <= n ->
  exists r, retour_g W c [1%nat; O] j n R -->+ W <* [1;1;1] <{{A}} [1] *> r.
Proof.
  intros Hn. destruct (fusion_10_k_vide W 0 c Hc j n R Hn) as [c' [j' [_ [_ H]]]].
  rewrite retour_k_1, mur_k_0 in H.
  exists ([0;0;0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R). exact H.
Qed.

(* F19Vide.fin_niveau_10_j_plongee. *)
Corollary fin_niveau_10_j_plongee_k W c (Hc : offset c) j n R : 4 <= n ->
  exists K, retour_g W c [1%nat; O] j n R -->+ K /\ plongee_depuis (W <* [1;1;1]) K.
Proof.
  intros Hn. destruct (fin_niveau_10_j_g_k W c Hc j n R Hn) as [r Hr].
  exists (W <* [1;1;1] <{{A}} [1] *> r). split; [exact Hr | exists r; reflexivity].
Qed.

(* ====================================================================================================
   3. F1010.v : E1 suivie d'un bloc vide, liste 1 0 1 0 Z, toute queue j
   ==================================================================================================== *)

(* F1010.passage_1010 : pont_1010_g_k (fusion m = 0 puis pont, deja un corollaire de DefsK.v) puis passage_k
   avec la marque y + 1 sur le mur mur1010 W. *)
Theorem passage_1010_k W c (Hc : offset c) y Y' j n R : nz Y' -> 4 <= n ->
  exists k', k' <= 4 /\
  retour_g W c (1%nat :: O :: 1%nat :: O :: y :: Y') j n R -->+
  retour_g (mur_k y (mur1010 W)) c (Y' ++ [j]) O (n - k') R.
Proof.
  intros HY Hn.
  destruct (passage_k (mur1010 W) c Hc y Y' j (Y' ++ [j]) O n R (pas_A Y' j HY) Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. eapply progress_trans; [apply pont_1010_g_k | exact H].
Qed.

(* F1010.fin_niveau_1010_j_g : fusion (m = 0, x = 1, X' = [0]) puis pont_k_vide (m = 1) puis la traversee du mur
   mur_pont 1 (W 111) = W 111 1110 1110 par le front 1 0 0 0 (traversee_pont_1000). *)
Theorem fin_niveau_1010_j_g_k W c (Hc : offset c) j n R : 4 <= n ->
  exists c' j', offset c' /\
  retour_g W c [1%nat; O; 1%nat; O] j n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (pont_k_vide (mur_k 0 W) 1 c Hc j n R Hn) as [c' [j' [Hc' [_ H]]]].
  exists c', j'. split; [exact Hc' |].
  rewrite <- (retour_k_1 W c _ j n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 c 1 [O] j n R) |].
  eapply progress_evstep_trans; [exact H |].
  rewrite mur_k_0. fol (traversee_pont_1000 1 (W <* [1;1;1])). fin.
Qed.

(* F1010.fin_niveau_1010_j_plongee. *)
Corollary fin_niveau_1010_j_plongee_k W c (Hc : offset c) j n R : 4 <= n ->
  exists K, retour_g W c [1%nat; O; 1%nat; O] j n R -->+ K /\ plongee_depuis (W <* [1;1;1]) K.
Proof.
  intros Hn. destruct (fin_niveau_1010_j_g_k W c Hc j n R Hn) as [c' [j' [_ H]]].
  eexists. split; [exact H | eexists; reflexivity].
Qed.

(* Les trois lemmes a j = 0 de F19Vide.v (rubans exacts, calcul direct dans F19Vide.v) : l'equation
   4 + c = c' + 3 j' avec c' offset n'a qu'une solution, d'ou le ruban exact. *)
Lemma offset_unique c' j' v : offset c' -> v = c' + 3 * j' ->
  (v = 10 -> c' = 7 /\ j' = 1%nat) /\ (v = 11 -> c' = 2 /\ j' = 3) /\ (v = 6 -> c' = 6 /\ j' = O).
Proof. intros [E | [E | E]] Ev; subst c'; repeat split; lia. Qed.

(* F19Vide.fin_niveau_1010_c6_g. *)
Theorem fin_niveau_1010_c6_g_k W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 1%nat; O] O n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0;1;1;1;0] *> [1]^^7 *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (pont_k_vide (mur_k 0 W) 1 6 ltac:(offc) O n R Hn) as [c' [j' [Hc' [E H]]]].
  destruct (offset_unique c' j' _ Hc' E) as [[Ec Ej] _]; [reflexivity |]. subst c' j'.
  rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 1 [O] O n R) |].
  eapply progress_evstep_trans; [exact H |].
  rewrite mur_k_0. fol (traversee_pont_1000 1 (W <* [1;1;1])). fin.
Qed.

(* F19Vide.fin_niveau_1010_c7_g. *)
Theorem fin_niveau_1010_c7_g_k W n R : 4 <= n ->
  retour_g W 7 [1%nat; O; 1%nat; O] O n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0] *> [1]^^9 *> [0;1;1] *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (pont_k_vide (mur_k 0 W) 1 7 ltac:(offc) O n R Hn) as [c' [j' [Hc' [E H]]]].
  destruct (offset_unique c' j' _ Hc' E) as [_ [[Ec Ej] _]]; [reflexivity |]. subst c' j'.
  rewrite <- (retour_k_1 W 7 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 7 1 [O] O n R) |].
  eapply progress_evstep_trans; [exact H |].
  rewrite mur_k_0. fol (traversee_pont_1000 1 (W <* [1;1;1])). fin.
Qed.

(* F19Vide.fin_niveau_1010_c2_g. *)
Theorem fin_niveau_1010_c2_g_k W n R : 4 <= n ->
  retour_g W 2 [1%nat; O; 1%nat; O] O n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0;0] *> [1]^^6 *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (pont_k_vide (mur_k 0 W) 1 2 ltac:(offc) O n R Hn) as [c' [j' [Hc' [E H]]]].
  destruct (offset_unique c' j' _ Hc' E) as [_ [_ [Ec Ej]]]; [reflexivity |]. subst c' j'.
  rewrite <- (retour_k_1 W 2 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 2 1 [O] O n R) |].
  eapply progress_evstep_trans; [exact H |].
  rewrite mur_k_0. fol (traversee_pont_1000 1 (W <* [1;1;1])). fin.
Qed.

(* F19Vide.fin_niveau_1010_tous_g. *)
Corollary fin_niveau_1010_tous_g_k W c (Hc : offset c) n R : 4 <= n ->
  exists r, retour_g W c [1%nat; O; 1%nat; O] O n R -->+ W <* [1;1;1] <{{A}} [1] *> r.
Proof.
  intros Hn. destruct (fin_niveau_1010_j_g_k W c Hc O n R Hn) as [c' [j' [_ H]]].
  eexists. exact H.
Qed.

(* ====================================================================================================
   4. Les fermetures de PM avec cas restants (F19Vide.fermeture_pm_g2, FermeturePM.fermeture_pm_g3)
   ==================================================================================================== *)

(* FermeturePM.fermeture_pm_g3 : cas particulier de fermeture_pm_complete (FermetureK.v) ; la restriction PM2 et le
   disjoint reste_pm3 ne servent plus (on prend toujours la branche de droite). *)
Theorem fermeture_pm_g3_k W c (Hc : offset c) Ls j n R : PM2 Ls j -> 4 <= n ->
  reste_pm3 Ls j \/
  exists W' K, retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j' k, k <= 4 /\ K = retour_g W' c Ls' j' (n - k) R /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros [HL _] Hn. right.
  destruct (fermeture_pm_complete W c Hc Ls j n R HL Hn) as [W' [K [_ H]]]. exists W', K. exact H.
Qed.

(* F19Vide.fermeture_pm_g2 : ici le mur de sortie est fixe a W 111, donc on ne peut pas prendre la branche generale
   (fermeture_pm_complete donne un mur de la grammaire) : on refait les cas de tete avec tete10_cas (PM.v) et les
   mecanismes k = 1 (passage_k m = 0, fusion_10_k_vide m = 0, fusion puis pont_k_vide puis traversee). *)
Theorem fermeture_pm_g2_k W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  reste_pm Ls j \/
  exists k K, k <= 4 /\ retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j', K = retour_g (W <* [1;1;1]) c Ls' j' (n - k) R /\ PM Ls' j')
    \/ plongee_depuis (W <* [1;1;1]) K ).
Proof.
  intros HL Hn.
  destruct (tete10_dec Ls) as [[X EX] | Ht].
  - subst Ls. destruct (tete10_cas X HL) as [[Z [EZ HZ]] | [[Z1 [EZ HZ1]] | [EX | [b [Y [EY Hb]]]]]].
    + left. left. exists Z. subst X. auto.
    + subst X.
      destruct (list_eq_dec Nat.eq_dec Z1 []) as [E1 | E1]; destruct (Nat.eq_dec j O) as [Ej | Ej].
      * subst Z1 j. right. destruct (fin_niveau_1010_j_plongee_k W c Hc O n R Hn) as [K [HK Hpl]].
        exists O, K. split; [lia |]. split; [exact HK |]. right. exact Hpl.
      * left. right. left. exists Z1. split; [reflexivity | intros [_ E]; exact (Ej E)].
      * left. right. left. exists Z1. split; [reflexivity | intros [E _]; exact (E1 E)].
      * left. right. left. exists Z1. split; [reflexivity | intros [E _]; exact (E1 E)].
    + subst X. right. destruct (fin_niveau_10_j_plongee_k W c Hc j n R Hn) as [K [HK Hpl]].
      exists O, K. split; [lia |]. split; [exact HK |]. right. exact Hpl.
    + subst X. left. right. right. exists b, Y. auto.
  - right. destruct (ps_pas Ls HL Ht j) as [Ls' [j' [Hp HL']]].
    destruct (passage_k W c Hc 0 Ls j Ls' j' n R Hp Hn) as [k' [Hk H]].
    rewrite retour_k_1, mur_k_0 in H.
    destruct HL' as [HPS | [Z1 [HZ1 E]]].
    + exists k', (retour_g (W <* [1;1;1]) c Ls' j' (n - k') R). split; [exact Hk |]. split; [exact H |].
      left. exists Ls', j'. auto.
    + subst Ls'.
      destruct (fin_niveau_bloc_vide_g (W <* [1;1;1]) c Hc Z1 j' (n - k') R (PS_headok Z1 HZ1)) as [R' [_ Hr]].
      exists k', (W <* [1;1;1] <{{A}} [1;0;0;1;1;1;1] *> [1] *> R'). split; [exact Hk |].
      split; [eapply progress_trans; [exact H | exact Hr] |].
      right. exists ([0;0;1;1;1;1] *> [1] *> R'). reflexivity.
Qed.

(* ====================================================================================================
   5. Table11.v : les onze configurations "1 0 x 0 ..." avec leurs rubans
   ==================================================================================================== *)

(* Fin de niveau par bloc vide, queue T0, ruban exact : depuis retour_g W' c (0 :: Y) 0 n' R, si ce qui suit le
   premier bloc vide s'ecrit 0 1^(m+1) r, la tete arrive en A sur le sommet de W' avec 1 0 0 1111 1^(m+1) r a
   droite (Plongee.bloc_vide_tete, brique elementaire : 19 pas, le mur n'est pas lu). *)
Lemma fin_vide_T0 W' c Y m n' R r :
  blocks Y *> [0] *> [1]^^(c + 3 * 0) *> [0]^^n' *> R = [0] *> [1]^^(S m) *> r ->
  retour_g W' c (O :: Y) O n' R -->+ W' <{{A}} [1;0;0;1;1;1;1] *> [1]^^(S m) *> r.
Proof.
  intros E. unfold retour_g, qz. rewrite blocks_cons. rewrite E.
  replace (3 * 0) with O by lia. cbn [lpow].
  replace ([0;1;1;1;1] *> [0] *> [] *> [0] *> [1]^^(S m) *> r) with ([0;1;1;1;1;0;0] *> [1]^^(S m) *> r)
    by reflexivity.
  apply bloc_vide_tete.
Qed.

(* 1. [1;0;2;0] c = 6 : fusion (marque 4 devant [0]) puis pont_k_vide (quatre zeros lus, 10 = 7 + 3) puis la
   traversee de mur_pont 2 (W 111) = mur_de W [Ppont 2; P111]. Ruban EXACT de Table11.t1020_6. *)
Theorem t1020_6_k W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 2; O] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (pont_k_vide (mur_k 0 W) 2 6 ltac:(offc) O n R Hn) as [c' [j' [Hc' [E H]]]].
  destruct (offset_unique c' j' _ Hc' E) as [[Ec Ej] _]; [reflexivity |]. subst c' j'.
  rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O] O n R) |].
  eapply progress_evstep_trans; [exact H |].
  rewrite mur_k_0. fol (plongee_pieces [Ppont 2; P111] W). fin.
Qed.

(* Les dix autres : un passage ordinaire consomme k' <= 4 zeros (passage_k) ; Table11.v dit k' = 4 par calcul
   direct, ce que les theoremes generaux ne donnent pas. Le ruban a gauche des zeros est celui de Table11.v. *)

(* 2. [1;0;2;0;0] c = 6 : fusion, pont_k_00 (liste vide), passage A ([] -> [0]) sur mur_pont 2 (W 111),
   fin de niveau, traversee de mur_de W [Pk 0; Ppont 2; P111]. *)
Theorem t10200_6_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 6 [1%nat; O; 2; O; O] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 2 (mur_k 0 W)) 6 ltac:(offc) 0 [] O [O] O n R (pas_A [] O (Forall_nil _)) Hn)
    as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O; O] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 6 [] O n R) |].
  rewrite <- retour_k_1. eapply progress_trans; [exact H |].
  eapply progress_evstep_trans; [apply (fin_vide_T0 _ 6 [] 5 (n - k') R ([0]^^(n - k') *> R)); reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 0; Ppont 2; P111] W). fin.
Qed.

(* 3 a 5. [1;0;2;0;0;2;0;x] : fusion, pont_k_00 (liste [2;0;x]), passage B ([2;0;x] -> [0;1;x+1;0]),
   fin de niveau, traversee de mur_de W [Pk 0; Ppont 2; P111]. *)
Theorem t10200201_6_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 6 [1%nat; O; 2; O; O; 2; O; 1%nat] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 2 (mur_k 0 W)) 6 ltac:(offc) 0 [2; O; 1%nat] O [O; 1%nat; 2; O] O n R
              (pas_B [] 0 [1%nat] O [2; O] O (Forall_nil _) (pas_A [2] O (nz_single 2 ltac:(lia)))) Hn)
    as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O; O; 2; O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 6 [2; O; 1%nat] O n R) |].
  rewrite <- retour_k_1. eapply progress_trans; [exact H |].
  eapply progress_evstep_trans;
    [apply (fin_vide_T0 _ 6 [1%nat; 2; O] 2 (n - k') R ([0] *> [1]^^6 *> [0;0] *> [1]^^6 *> [0]^^(n - k') *> R));
     reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 0; Ppont 2; P111] W). fin.
Qed.

Theorem t10200202_7_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 7 [1%nat; O; 2; O; O; 2; O; 2] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 2 (mur_k 0 W)) 7 ltac:(offc) 0 [2; O; 2] O [O; 1%nat; 3; O] O n R
              (pas_B [] 0 [2] O [3; O] O (Forall_nil _) (pas_A [3] O (nz_single 3 ltac:(lia)))) Hn)
    as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 7 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 7 2 [O; O; 2; O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 7 [2; O; 2] O n R) |].
  rewrite <- retour_k_1. eapply progress_trans; [exact H |].
  eapply progress_evstep_trans;
    [apply (fin_vide_T0 _ 7 [1%nat; 3; O] 2 (n - k') R ([0] *> [1]^^9 *> [0;0] *> [1]^^7 *> [0]^^(n - k') *> R));
     reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 0; Ppont 2; P111] W). fin.
Qed.

Theorem t10200204_2_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 2 [1%nat; O; 2; O; O; 2; O; 4] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 2 (mur_k 0 W)) 2 ltac:(offc) 0 [2; O; 4] O [O; 1%nat; 5; O] O n R
              (pas_B [] 0 [4] O [5; O] O (Forall_nil _) (pas_A [5] O (nz_single 5 ltac:(lia)))) Hn)
    as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 2 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 2 2 [O; O; 2; O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 2 [2; O; 4] O n R) |].
  rewrite <- retour_k_1. eapply progress_trans; [exact H |].
  eapply progress_evstep_trans;
    [apply (fin_vide_T0 _ 2 [1%nat; 5; O] 2 (n - k') R ([0] *> [1]^^15 *> [0;0] *> [1]^^2 *> [0]^^(n - k') *> R));
     reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 0; Ppont 2; P111] W). fin.
Qed.

(* 6 a 8. [1;0;2;0;2;0;x] : fusion (marque 4), pont (marque 3 devant [0;x]), pont (marque x+2 devant []),
   passage A ([] -> [0]) avec la marque x+2, fin de niveau, traversee de mur_de W [Pk (x+1); Ppont 1; Ppont 2; P111]. *)
Theorem t1020201_6_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 6 [1%nat; O; 2; O; 2; O; 1%nat] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 1 (mur_pont 2 (mur_k 0 W))) 6 ltac:(offc) 1 [] O [O] O n R
              (pas_A [] O (Forall_nil _)) Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O; 2; O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 2 6 1 [O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_pont 2 (mur_k 0 W)) 1 6 0 [] O n R) |].
  eapply progress_trans; [exact H |].
  eapply progress_evstep_trans; [apply (fin_vide_T0 _ 6 [] 5 (n - k') R ([0]^^(n - k') *> R)); reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 1; Ppont 1; Ppont 2; P111] W). fin.
Qed.

Theorem t1020202_7_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 7 [1%nat; O; 2; O; 2; O; 2] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 1 (mur_pont 2 (mur_k 0 W))) 7 ltac:(offc) 2 [] O [O] O n R
              (pas_A [] O (Forall_nil _)) Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 7 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 7 2 [O; 2; O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 2 7 1 [O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_pont 2 (mur_k 0 W)) 1 7 1 [] O n R) |].
  eapply progress_trans; [exact H |].
  eapply progress_evstep_trans; [apply (fin_vide_T0 _ 7 [] 6 (n - k') R ([0]^^(n - k') *> R)); reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 2; Ppont 1; Ppont 2; P111] W). fin.
Qed.

Theorem t1020204_2_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 2 [1%nat; O; 2; O; 2; O; 4] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 1 (mur_pont 2 (mur_k 0 W))) 2 ltac:(offc) 4 [] O [O] O n R
              (pas_A [] O (Forall_nil _)) Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 2 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 2 2 [O; 2; O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 2 2 1 [O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_pont 2 (mur_k 0 W)) 1 2 3 [] O n R) |].
  eapply progress_trans; [exact H |].
  eapply progress_evstep_trans; [apply (fin_vide_T0 _ 2 [] 1 (n - k') R ([0]^^(n - k') *> R)); reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 4; Ppont 1; Ppont 2; P111] W). fin.
Qed.

(* 9 a 11. [1;0;4;0;x] : fusion (marque 6 devant [0;x]), pont (marque x+2 devant []), passage A, fin de niveau,
   traversee de mur_de W [Pk (x+1); Ppont 4; P111]. *)
Theorem t10401_6_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 6 [1%nat; O; 4; O; 1%nat] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 4 (mur_k 0 W)) 6 ltac:(offc) 1 [] O [O] O n R (pas_A [] O (Forall_nil _)) Hn)
    as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 4 [O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 4 6 0 [] O n R) |].
  eapply progress_trans; [exact H |].
  eapply progress_evstep_trans; [apply (fin_vide_T0 _ 6 [] 5 (n - k') R ([0]^^(n - k') *> R)); reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 1; Ppont 4; P111] W). fin.
Qed.

Theorem t10402_7_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 7 [1%nat; O; 4; O; 2] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 4 (mur_k 0 W)) 7 ltac:(offc) 2 [] O [O] O n R (pas_A [] O (Forall_nil _)) Hn)
    as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 7 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 7 4 [O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 4 7 1 [] O n R) |].
  eapply progress_trans; [exact H |].
  eapply progress_evstep_trans; [apply (fin_vide_T0 _ 7 [] 6 (n - k') R ([0]^^(n - k') *> R)); reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 2; Ppont 4; P111] W). fin.
Qed.

Theorem t10404_2_k W n R : 4 <= n -> exists k', k' <= 4 /\
  retour_g W 2 [1%nat; O; 4; O; 4] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1;1;1] *> [0]^^(n - k') *> R.
Proof.
  intros Hn.
  destruct (passage_k (mur_pont 4 (mur_k 0 W)) 2 ltac:(offc) 4 [] O [O] O n R (pas_A [] O (Forall_nil _)) Hn)
    as [k' [Hk H]].
  exists k'. split; [exact Hk |].
  rewrite <- (retour_k_1 W 2 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 2 4 [O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 4 2 3 [] O n R) |].
  eapply progress_trans; [exact H |].
  eapply progress_evstep_trans; [apply (fin_vide_T0 _ 2 [] 1 (n - k') R ([0]^^(n - k') *> R)); reflexivity |].
  rewrite mur_k_0. fol (plongee_pieces [Pk 4; Ppont 4; P111] W). fin.
Qed.

(* Table11.table11_plongee et FermeturePM.sorties_table11 : c'est PlongeeK.table11_plongee_W (meme type). *)
Theorem table11_plongee_k W c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists K, retour_g W c Ls O n R -->+ K /\ plongee_depuis W K.
Proof. exact (table11_plongee_W W c Ls n R). Qed.

(* Table11.table11_plongee_complete : le precedent puis Plongee.plongee_evstep. *)
Corollary table11_plongee_complete_k W0 m c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists r, retour_g (W0 <* [1]^^m <* [1]) c Ls O n R -->+ W0 <{{A}} [1] *> [0]^^(S m) *> r.
Proof.
  intros Hin Hn. destruct (table11_plongee_k (W0 <* [1]^^m <* [1]) c Ls n R Hin Hn) as [K [HK [r E]]].
  subst K. exists r. eapply progress_evstep_trans; [exact HK | apply (plongee_evstep m W0 r)].
Qed.
