(* Machine 2 : le budget de zeros d'un niveau (carte F5, F12, F22), 10 decembre 2026.

   Question : le compteur de repousse ne sous un mur neuf (ReveilGeneral.fond_reveil_6, fond_reveil_7_1, fond_reveil_7_3)
   n'a a sa droite que  0 0 ++ debris, alors que les lemmes de jonction demandent 4 (Jonction.jonction), 6 (jonction_1)
   ou 16 (jonction_totale_nz, 16 + 4 * longueur pour gelee2) zeros ; Phi.phi demande 220 zeros a la plongee suivante
   vers le ruban vide. D'ou viennent les zeros ? De la plongee elle-meme : chaque case du mur mange devient un 0
   (Regles.eat), et un passage ordinaire (marque 1, relation pas) pose exactement trois 1 sur le mur (Regles.passage_g).
   Les pieces marquees de la grammaire (mur_k m avec m >= 1, mur_pont m) laissent en revanche des debris qui
   contiennent des 1 (PlongeeK.debris_piece) : seuls les passages ordinaires alimentent le budget.

   Invariant retenu : la BASE d'un niveau. Un niveau PM de base W ne produit que des retours PM sur des murs de la
   grammaire poses sur W, et toute plongee qu'il engendre descend jusqu'a W (niveau_W, d'apres PlongeeK.fermeture_pm_W
   et plongee_murk). Si les p premiers passages du niveau sont ordinaires (relation [chaine], p pas de la relation pas),
   la base peut etre deplacee de W a W 1^(3p) (chaine_g) : toute plongee ulterieure mange ces 3p uns et les rend sous
   forme de 3p zeros contigus, devant les debris des pieces posees ensuite.

   Resultats :
   1. chaine_g : p passages ordinaires enchaines, mur W 1^(3p), au plus 4p zeros du contexte consommes.
   2. niveau_W : le niveau PM de base W est clos (retour PM sur un mur de la grammaire posee sur W) et plonge sur W.
   3. fond_rstack_11_plein : sous un mur neuf  rstack L'' (B' 0 0) 1 1 1^(3p)  coiffe de pieces, la plongee rend le
      compteur de remontee  B' A> 0 1111 blocks L'' 0^(3p + 2) debris qs r  (budget 3p + 2).
   4. fond_jonction_reveil_6 : pour c = 6 (quatre trous), L sans bloc vide, j >= 1 (ou g <= 1), des que p >= 5
      (3p + 2 >= 16), la jonction Jonction.jonction_totale_nz s'applique : retour dans le moule ou nouveau debut de
      plongee (arrivee 8). fond_jonction_reveil_6_pm : le meme enonce depuis le passage de collision (reveil_general),
      sous l'hypothese  chaine p F1 0 Lp jp  sur la liste reveillee.
   5. fond_reveil_7_1_plein, fond_reveil_7_3_plein : pour c = 7, des que p >= 2 (3p + 2 >= 6), jonction_1 plonge sur
      B' 1^7 et le second fond rend le compteur  L ++ [j + 1]  (ou L ++ [j; 1; 0]) avec EXACTEMENT 7 zeros puis la
      relique 1^7 : ce second fond n'est pas couvert (voir README, exceptions).
   6. Phi : pas_fun (version calculable de la relation pas, pas_fun_sound) ; la liste de Phi fait 18 passages
      ordinaires (phi_chaine_18, par calcul), le mur plein atteint 1^219 (phi_219) ; toute plongee du niveau de base
      1^219 arrive sur le ruban vide avec 221 zeros (plongee_219) et Phi.phi s'applique (phi_boucle) : la fleche
      F18 -> F12 -> F18 est fermee en forme, avec le contexte  0 debris qs r  pour le tour suivant.

   Ce qui n'est PAS prouve : qu'un niveau quelconque fasse p passages ordinaires (c'est une propriete de sa liste :
   la liste [1; 0] n'en fait aucun, [2; 0; 1] un seul) ; la jonction du second fond de c = 7 (relique 1^7 a 7 zeros) ;
   le cas c = 6 avec g = 2 ou 3 et j = 0 (la liste gelee contient un chiffre nul) ; le tour suivant de Phi au-dela de
   ses zeros explicites (les debris des pieces sont des obstacles : collision, carte F9). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Niveau Fond Jonction JonctionMoule JonctionBalayee PM F19 FermeturePM DefsK FermetureK PlongeeK FondReel FondReel2 FondReel3 Phi ReveilGeneral.

(* ---------- 0. Outils sur les suites de 1 ---------- *)

Lemma ones_add a b (W : side) : W <* [1]^^a <* [1]^^b = W <* [1]^^(b + a).
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

Lemma zeros_add a b (X : side) : [0]^^a *> [0]^^b *> X = [0]^^(a + b) *> X.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

(* ---------- 1. Chaines de passages ordinaires ---------- *)

(* p pas successifs de la relation pas (regles A, B, C). *)
Inductive chaine : nat -> list nat -> nat -> list nat -> nat -> Prop :=
| chaine_0 : forall Ls j, chaine 0 Ls j Ls j
| chaine_S : forall p Ls j L1 j1 Ls' j', pas Ls j L1 j1 -> chaine p L1 j1 Ls' j' -> chaine (S p) Ls j Ls' j'.

(* p passages ordinaires : le mur recoit 1^(3p), au plus 4p zeros du contexte sont consommes. *)
Theorem chaine_g c (Hc : offset c) p Ls j Ls' j' : chaine p Ls j Ls' j' ->
  forall W n R, 4 * p <= n ->
  exists k, k <= 4 * p /\ retour_g W c Ls j n R -->* retour_g (W <* [1]^^(3 * p)) c Ls' j' (n - k) R.
Proof.
  intros Hch. induction Hch as [Ls j | p Ls j L1 j1 Ls' j' Hp Hch IH]; intros W n R Hn.
  - exists O. split; [lia |]. rewrite Nat.sub_0_r. cbn [lpow]. apply evstep_refl.
  - destruct (passage_g W c Hc Ls j L1 j1 n R Hp ltac:(lia)) as [k1 [Hk1 H1]].
    destruct (IH (W <* [1;1;1]) (n - k1) R ltac:(lia)) as [k2 [Hk2 H2]].
    exists (k1 + k2). split; [lia |].
    eapply evstep_trans; [apply progress_evstep, H1 |].
    replace (n - k1 - k2) with (n - (k1 + k2)) in H2 by lia.
    change (W <* [1;1;1]) with (W <* [1]^^3) in H2. rewrite ones_add in H2.
    replace (3 * p + 3) with (3 * S p) in H2 by lia. exact H2.
Qed.

(* ---------- 2. Un niveau PM de base W ---------- *)

(* Tout retour PM sur un mur W' de la grammaire posee sur W atteint un retour PM sur un mur de la grammaire posee sur W,
   ou un debut de plongee sur W lui-meme (plongee_W : front 1 0 0, debris des pieces, reste connu). L'ensemble des
   retours PM sur les murs de la grammaire posee sur W est donc clos, et toutes ses plongees descendent jusqu'a W. *)
Theorem niveau_W W W' c (Hc : offset c) Ls j n R : MurK W W' -> PM Ls j -> 4 <= n ->
  exists K, retour_g W' c Ls j n R -->+ K /\
    ( (exists W'' Ls' j' k', MurK W W'' /\ k' <= 4 /\ K = retour_g W'' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ plongee_W W c n R K ).
Proof.
  intros HW HL Hn.
  destruct (fermeture_pm_W W' c Hc Ls j n R HL Hn) as [K [HK [[W'' [Ls' [j' [k' [HW' H]]]]] | [ps [r0 [E Hr]]]]]].
  - exists K. split; [exact HK |]. left. exists W'', Ls', j', k'. split; [exact (MurK_trans _ _ _ HW HW') | exact H].
  - subst K. destruct (plongee_murk W W' HW) as [qs [_ Hp]].
    exists (W <{{A}} [1;0;0] *> debris (ps ++ qs) *> r0). split.
    + eapply progress_evstep_trans; [exact HK |]. rewrite debris_app, Str_app_assoc. apply Hp.
    + right. unfold plongee_W. exists (ps ++ qs), r0. split; [reflexivity | exact Hr].
Qed.

(* Le premier pas d'un niveau PM pose toujours une piece pleine : la sortie est sur un mur de la grammaire posee sur
   W 111 (= mur_k 0 W). C'est PlongeeK.fermeture_pm_kp avec la base deplacee d'une piece. *)
Theorem premier_pas_111 W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  exists K, retour_g W c Ls j n R -->+ K /\ sortie_kp (mur_k 0 W) c n R K.
Proof.
  intros HPS Hn. rewrite <- (retour_k_1 W c Ls j n R).
  destruct (tete10_dec Ls) as [[X EX] | Ht].
  - subst Ls. pose proof (PS_10_tail X HPS) as HX.
    destruct X as [|x X'].
    + destruct (fusion_10_k_vide W 0 c Hc j n R Hn) as [c' [j' [Hc' [_ H]]]].
      eexists. split; [exact H |]. apply (sortie_kp_vide (mur_k 0 W) (mur_k 0 W)); [apply MurK_refl |]. exists c', j'. auto.
    + destruct (PS_cons_inv x X' HX) as [HX' | EX'].
      * destruct (fermeture_kp (mur_k 0 W) x c Hc X' j n R HX' Hn) as [K [HK Hs]].
        exists K. split; [eapply progress_trans; [apply fusion_10_k_g | exact HK] | exact Hs].
      * subst X'. exists (retour_g (mur_pont x (mur_k 0 W)) c [] j n R). split.
        { apply fusion_pont_00. }
        { apply sortie_kp_retour; [apply MurK_pont1 | left; exact PS_nil]. }
  - destruct (ps_pas Ls HPS Ht j) as [Ls' [j' [Hp HL']]].
    destruct (passage_k W c Hc 0 Ls j Ls' j' n R Hp Hn) as [k' [Hk H]].
    exists (retour_g (mur_k 0 W) c Ls' j' (n - k') R). split; [exact H |].
    left. exists (mur_k 0 W), Ls', j', k'. split; [apply MurK_refl |]. split; [exact Hk |].
    split; [reflexivity | exact HL'].
Qed.

(* ---------- 3. Le fond sous un mur neuf a base pleine ---------- *)

(* Le mur neuf  rstack L'' (B' 0 0) 1 1  (ReveilGeneral.fond_rstack_11) prolonge de 3p uns, coiffe de pieces :
   la plongee rend le compteur de remontee de liste L'' avec 3p + 2 zeros puis les debris des pieces. *)
Lemma mur_11_plein (X : side) p : X <* [1;1] <* [1]^^(3 * p) = X <* [1]^^(3 * p + 1) <* [1].
Proof.
  change (X <* [1;1]) with (X <* [1]^^2). rewrite ones_add.
  change (X <* [1]^^(3 * p + 1) <* [1]) with ([1]^^1 *> [1]^^(3 * p + 1) *> X).
  rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia.
Qed.

Theorem fond_rstack_11_plein B' L'' p W' : MurK (rstack L'' (B' <* [0;0]) <* [1;1] <* [1]^^(3 * p)) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    B' {{A}}> [0;1;1;1;1] *> blocks L'' *> [0]^^(3 * p + 2) *> debris qs *> r.
Proof.
  intros HM. destruct (plongee_murk _ W' HM) as [qs [_ Hp]]. exists qs. intros r.
  eapply evstep_progress_trans; [apply Hp |].
  rewrite mur_11_plein.
  eapply evstep_progress_trans; [apply (eat (3 * p + 1) (rstack L'' (B' <* [0;0])) ([0;0] *> debris qs *> r)) |].
  replace ([1] *> [0]^^(S (3 * p + 1)) *> [0;0] *> debris qs *> r)
    with ([1] *> [0;0] *> [0]^^(3 * p + 2) *> debris qs *> r).
  2: { change ([0;0] *> [0]^^(3 * p + 2) *> debris qs *> r) with ([0]^^2 *> [0]^^(3 * p + 2) *> debris qs *> r).
       change ([0]^^(S (3 * p + 1)) *> [0;0] *> debris qs *> r) with ([0]^^(S (3 * p + 1)) *> [0]^^2 *> debris qs *> r).
       rewrite !zeros_add. do 3 f_equal. lia. }
  eapply evstep_progress_trans; [apply plongee_debris |]. apply fond_debris.
Qed.

(* ---------- 4. Jonction du fond sous un mur neuf de c = 6 ---------- *)

(* La liste gelee sous un mur neuf de c = 6 est sans chiffre nul et non vide des que L l'est et (g <= 1 ou j >= 1). *)
Lemma liste_reveil_6_nz L j g : nz L -> (g <= 1 \/ 1 <= j) -> g <= 3 ->
  nz (liste_reveil_6 L j g) /\ liste_reveil_6 L j g <> [].
Proof.
  intros HL Hj Hg. destruct g as [|[|[|[|g]]]]; [| | | | lia]; cbn [liste_reveil_6]; split;
    try (apply nz_app; split; [exact HL | repeat (apply nz_cons; split; [lia |]); constructor]);
    try (destruct L; discriminate).
Qed.

(* Budget 3p + 2 >= 16 : la jonction du compteur de remontee (Jonction.jonction_totale_nz) : retour au mur dans le
   moule (au plus 8 zeros consommes) ou debut de plongee. *)
Theorem fond_jonction_reveil_6 W L j g p W' r : g <= 3 -> nz L -> (g <= 1 \/ 1 <= j) -> 5 <= p ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g <* [1]^^(3 * p)) W' ->
  exists qs K, W' <{{A}} [1;0;0] *> r -->+ K /\ arrivee 8 (3 * p + 2) (debris qs *> r) K.
Proof.
  intros Hg HL Hj Hp HM. rewrite (mur_reveil_6 _ _ _ _ Hg) in HM.
  destruct (fond_rstack_11_plein (W <* [1;1;1]) (liste_reveil_6 L j g) p W' HM) as [qs Hf].
  destruct (liste_reveil_6_nz L j g HL Hj Hg) as [Hnz Hne].
  destruct (jonction_totale_nz (W <* [1;1;1]) (liste_reveil_6 L j g) (3 * p + 2) (debris qs *> r) Hnz Hne ltac:(lia))
    as [K [HK Ha]].
  exists qs, K. split; [eapply progress_evstep_trans; [apply Hf | exact HK] | exact Ha].
Qed.

(* Depuis le passage de collision (ReveilGeneral.reveil_general) : si la liste reveillee F1 fait p >= 5 passages
   ordinaires (chaine p F1 0 Lp jp), la machine atteint le retour  retour_g (mur neuf 1^(3p)) cF Lp jp,  et toute
   plongee du niveau PM qui le suit (base : mur neuf 1^(3p), niveau_W) arrive au fond avec le budget 3p + 2 et sa
   jonction est faite. Les deux moities sont enoncees ensemble. *)
Theorem fond_jonction_reveil_6_pm W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) p Lp jp n r :
  pas F' 0 F1 0 -> chaine p F1 0 Lp jp -> nz L' -> (g <= 1 \/ 1 <= j') -> 5 <= p -> 4 + 4 * p <= n ->
  (exists k, k <= 4 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->*
    retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' 6 g <* [1]^^(3 * p)) cF Lp jp (n - k) r)
  /\ (forall W' r', MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' 6 g <* [1]^^(3 * p)) W' ->
      exists qs K, W' <{{A}} [1;0;0] *> r' -->+ K /\ arrivee 8 (3 * p + 2) (debris qs *> r') K).
Proof.
  intros Hp Hch HL' Hj Hp5 Hn. split.
  - destruct (reveil_general W 6 g ltac:(regulier_6) L j L' j' Hc F' F1 cF HcF n r Hp ltac:(lia)) as [k1 [Hk1 H1]].
    destruct (chaine_g cF HcF p F1 0 Lp jp Hch (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' 6 g) (n - k1) r ltac:(lia))
      as [k2 [Hk2 H2]].
    exists (k1 + k2). split; [lia |].
    eapply evstep_trans; [apply progress_evstep, H1 |]. replace (n - (k1 + k2)) with (n - k1 - k2) by lia. exact H2.
  - intros W' r' HM. apply (fond_jonction_reveil_6 W L' j' g p W' r' Hg HL' Hj Hp5 HM).
Qed.

(* ---------- 5. c = 7 : le second fond, a 7 zeros, devant la relique 1^7 ---------- *)

(* Sous un mur neuf de c = 7 (ReveilGeneral.fond_reveil_7_1) prolonge de 3p uns, p >= 2 : le compteur [1] a 3p + 2 >= 6
   zeros, Jonction.jonction_1 plonge sur  B' 1^7  et laisse la relique 1^7 ; le second fond (Fond.fond_niveau) rend le
   compteur de liste  L ++ [j + 1]  (queue vide) sur le mur W 111 avec exactement 7 zeros, puis la relique 1^7, puis
   3p - 4 zeros, puis les debris. Ce compteur n'est pas couvert par les lemmes de jonction (16 zeros demandes). *)
Lemma reveil_7_1_plein W L j p : mur_reveil (W <* [1;1;1] <* [0;0]) L j 7 1 <* [1]^^(3 * p) =
  rstack [1%nat] (rstack (L ++ [j + 1]) (W <* [1;1;1] <* [0;0]) <* [1;1] <* [0;0]) <* [1;1] <* [1]^^(3 * p).
Proof.
  rewrite mur_reveil_7_1. replace (j + 2) with (S (j + 1)) by lia. rewrite rstack_last_S. reflexivity.
Qed.

Theorem fond_reveil_7_1_plein W L j p W' : 2 <= p ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 7 1 <* [1]^^(3 * p)) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (L ++ [j + 1]) *> [0]^^7 *> [1]^^7 *> [0]^^(3 * p + 2 - 6) *> debris qs *> r.
Proof.
  intros Hp HM. rewrite reveil_7_1_plein in HM.
  destruct (fond_rstack_11_plein (rstack (L ++ [j + 1]) (W <* [1;1;1] <* [0;0]) <* [1;1]) [1%nat] p W' HM) as [qs Hf].
  exists qs. intros r.
  eapply progress_trans; [apply Hf |].
  eapply progress_trans; [apply jonction_1; lia |].
  change (rstack (L ++ [j + 1]) (W <* [1;1;1] <* [0;0]) <* [1;1] <* [1;1;1;1;1;1;1])
    with (rstack (L ++ [j + 1]) (W <* [1;1;1] <* [0;0]) <* [1]^^(S 7) <* [1]).
  apply (fond_niveau (L ++ [j + 1]) (W <* [1;1;1]) 7).
Qed.

Theorem fond_reveil_7_3_plein W L j p W' : 2 <= p ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 7 3 <* [1]^^(3 * p)) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (L ++ [j; 1%nat; O]) *> [0]^^7 *> [1]^^7 *> [0]^^(3 * p + 2 - 6) *> debris qs *> r.
Proof.
  intros Hp HM. rewrite mur_reveil_7_3 in HM.
  replace (L ++ [j; 1%nat; 1%nat]) with ((L ++ [j; 1%nat]) ++ [S O]) in HM by (rewrite <- app_assoc; reflexivity).
  rewrite rstack_last_S in HM.
  replace (L ++ [j; 1%nat; O]) with ((L ++ [j; 1%nat]) ++ [O]) by (rewrite <- app_assoc; reflexivity).
  change (rstack (L ++ [j; 1%nat]) (W <* [1;1;1] <* [0;0]) <* [1;1] <* [0] <* [0])
    with (rstack (L ++ [j; 1%nat]) (W <* [1;1;1] <* [0;0]) <* [1;1] <* [0;0]) in HM.
  destruct (fond_rstack_11_plein (rstack ((L ++ [j; 1%nat]) ++ [O]) (W <* [1;1;1] <* [0;0]) <* [1;1]) [1%nat] p W' HM) as [qs Hf].
  exists qs. intros r.
  eapply progress_trans; [apply Hf |].
  eapply progress_trans; [apply jonction_1; lia |].
  change (rstack ((L ++ [j; 1%nat]) ++ [O]) (W <* [1;1;1] <* [0;0]) <* [1;1] <* [1;1;1;1;1;1;1])
    with (rstack ((L ++ [j; 1%nat]) ++ [O]) (W <* [1;1;1] <* [0;0]) <* [1]^^(S 7) <* [1]).
  apply (fond_niveau ((L ++ [j; 1%nat]) ++ [O]) (W <* [1;1;1]) 7).
Qed.

(* ---------- 6. La relation pas, calculee ---------- *)

(* Premier bloc vide : Ls = P ++ 0 :: X avec P sans bloc vide. *)
Fixpoint split0 (Ls : list nat) : option (list nat * list nat) :=
  match Ls with
  | [] => None
  | O :: X => Some ([], X)
  | x :: Ls' => match split0 Ls' with None => None | Some (P, X) => Some (x :: P, X) end
  end.

Lemma split0_None Ls : split0 Ls = None -> nz Ls.
Proof.
  induction Ls as [|x Ls IH]; intros H; [constructor |].
  cbn in H. destruct x as [|x]; [discriminate |].
  destruct (split0 Ls) as [[P X] |] eqn:E; [discriminate |].
  apply nz_cons. split; [lia | apply IH; reflexivity].
Qed.

Lemma split0_Some Ls : forall P X, split0 Ls = Some (P, X) -> Ls = P ++ O :: X /\ nz P.
Proof.
  induction Ls as [|x Ls IH]; intros P X H; cbn in H; [discriminate |].
  destruct x as [|x].
  - injection H as E1 E2. subst. split; [reflexivity | constructor].
  - destruct (split0 Ls) as [[P' X'] |] eqn:E; [| discriminate].
    injection H as E1 E2. subst. destruct (IH P' X eq_refl) as [EL HP]. subst Ls.
    split; [reflexivity |]. apply nz_cons. split; [lia | exact HP].
Qed.

(* Dernier element : P = Pi ++ [l]. *)
Fixpoint fin (P : list nat) : option (list nat * nat) :=
  match P with
  | [] => None
  | [x] => Some ([], x)
  | x :: P' => match fin P' with None => None | Some (Pi, l) => Some (x :: Pi, l) end
  end.

Lemma fin_Some P : forall Pi l, fin P = Some (Pi, l) -> P = Pi ++ [l].
Proof.
  induction P as [|x P IH]; intros Pi l H; cbn in H; [discriminate |].
  destruct P as [|y P'].
  - injection H as E1 E2. subst. reflexivity.
  - destruct (fin (y :: P')) as [[Pi' l'] |] eqn:E; [| discriminate].
    injection H as E1 E2. subst. rewrite (IH Pi' l eq_refl). reflexivity.
Qed.

(* La relation pas, calculee avec un carburant (la profondeur de la regle B est bornee par la longueur). *)
Fixpoint pas_fun (fuel : nat) (Ls : list nat) (j : nat) : option (list nat * nat) :=
  match fuel with
  | O => None
  | S fuel =>
    match split0 Ls with
    | None => Some (Ls ++ [j], O)
    | Some (P, X) =>
      match fin P with
      | None => None
      | Some (_, O) => None
      | Some (P1, 1%nat) =>
        match fin P1 with
        | None => None
        | Some (_, O) => None
        | Some (P2, S a) =>
          match X with
          | [] => Some (P2, S a + 1 + j)
          | O :: _ => None
          | S b :: Y => Some (P2 ++ (S a + 1 + S b) :: Y, j)
          end
        end
      | Some (P1, S (S m)) =>
        match pas_fun fuel (fst (bump X j)) (snd (bump X j)) with
        | None => None
        | Some (X', j') => Some (P1 ++ m :: 1%nat :: X', j')
        end
      end
    end
  end.

Theorem pas_fun_sound fuel : forall Ls j Ls' j', pas_fun fuel Ls j = Some (Ls', j') -> pas Ls j Ls' j'.
Proof.
  induction fuel as [|fuel IH]; intros Ls j Ls' j' H; cbn [pas_fun] in H; [discriminate |].
  destruct (split0 Ls) as [[P X] |] eqn:E0.
  - destruct (split0_Some Ls P X E0) as [EL HP]. subst Ls.
    destruct (fin P) as [[P1 [|[|m]]] |] eqn:Ef; try discriminate.
    + (* dernier chiffre 1 : regle C *)
      rewrite (fin_Some P P1 1%nat Ef) in *.
      destruct (fin P1) as [[P2 [|a]] |] eqn:Ef2; try discriminate.
      rewrite (fin_Some P1 P2 (S a) Ef2) in *.
      apply nz_app in HP as [HP2 _]. apply nz_app in HP2 as [HP2 _].
      destruct X as [|[|b] Y]; try discriminate.
      * injection H as E1 E2. subst Ls' j'. rewrite <- !app_assoc. cbn [app]. apply pas_C0, HP2.
      * injection H as E1 E2. subst Ls' j'. rewrite <- !app_assoc. cbn [app]. apply pas_C1, HP2.
    + (* dernier chiffre m + 2 : regle B *)
      rewrite (fin_Some P P1 (S (S m)) Ef) in *. apply nz_app in HP as [HP1 _].
      destruct (pas_fun fuel (fst (bump X j)) (snd (bump X j))) as [[X' j1] |] eqn:Er; [| discriminate].
      injection H as E1 E2. subst Ls' j'. rewrite <- !app_assoc. cbn [app]. apply pas_B; [exact HP1 | apply IH, Er].
  - apply split0_None in E0. injection H as E1 E2. subst. apply pas_A, E0.
Qed.

(* p passages calcules. *)
Fixpoint chaine_fun (p : nat) (Ls : list nat) (j : nat) : option (list nat * nat) :=
  match p with
  | O => Some (Ls, j)
  | S p => match pas_fun (S (length Ls)) Ls j with None => None | Some (L1, j1) => chaine_fun p L1 j1 end
  end.

Theorem chaine_fun_sound p : forall Ls j Ls' j', chaine_fun p Ls j = Some (Ls', j') -> chaine p Ls j Ls' j'.
Proof.
  induction p as [|p IH]; intros Ls j Ls' j' H; cbn [chaine_fun] in H.
  - injection H as E1 E2. subst. apply chaine_0.
  - destruct (pas_fun (S (length Ls)) Ls j) as [[L1 j1] |] eqn:E; [| discriminate].
    apply (chaine_S p Ls j L1 j1); [apply (pas_fun_sound _ _ _ _ _ E) | apply IH, H].
Qed.

(* ---------- 7. Phi : les 220 zeros de la plongee suivante ---------- *)

(* La liste que Phi rend (Phi.phi), et son etat apres 18 passages ordinaires (ligne 18 de
   bb6/collision/f9/resultats/phi-220-passages.txt). *)
Definition Lphi : list nat := [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2].
Definition L18 : list nat := [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2; 2; 1%nat; 1%nat; O; 1%nat; 1%nat].

Lemma phi_chaine_18 : chaine 18 Lphi 6 L18 O.
Proof. apply chaine_fun_sound. vm_compute. reflexivity. Qed.

Lemma L18_PM : PM L18 O.
Proof.
  unfold PM, L18.
  change [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2; 2; 1%nat; 1%nat; O; 1%nat; 1%nat]
    with ([2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2; 2; 1%nat; 1%nat] ++ (O :: [1%nat; 1%nat])).
  apply PS_intro.
  - repeat (apply nz_cons; split; [lia |]). constructor.
  - apply PR_sub. apply PS_nz. repeat (apply nz_cons; split; [lia |]). constructor.
  - intros _. discriminate.
Qed.

(* Depuis le fond sur ruban vide avec 220 + n zeros (72 <= n) : Phi, puis 18 passages ordinaires : retour PM sur le mur
   plein 1^219 pose sur le ruban vide, au plus 72 zeros consommes. *)
Theorem phi_219 n r : 72 <= n ->
  exists k, k <= 72 /\
  const 0 <{{A}} [1] *> [0]^^220 *> [0]^^n *> r -->+ retour_g (const 0 <* [1]^^219) 7 L18 O (n - k) r.
Proof.
  intros Hn.
  destruct (chaine_g 7 ltac:(offset_7) 18 Lphi 6 L18 O phi_chaine_18 (const 0 <* [1]^^165) n r ltac:(lia)) as [k [Hk H]].
  exists k. split; [lia |].
  eapply progress_evstep_trans; [apply phi |]. rewrite ones_add in H. exact H.
Qed.

(* Toute plongee du niveau de base 1^219 (niveau_W : les retours PM sont sur des murs de la grammaire posee sur 1^219,
   les plongees descendent jusqu'a 1^219) arrive sur le ruban vide avec 221 zeros : Phi.phi s'applique. *)
Theorem plongee_219 W' r : MurK (const 0 <* [1]^^219) W' ->
  exists qs, W' <{{A}} [1;0;0] *> r -->* const 0 <{{A}} [1] *> [0]^^220 *> [0]^^1 *> debris qs *> r.
Proof.
  intros HM. destruct (plongee_murk _ W' HM) as [qs [_ Hp]]. exists qs.
  eapply evstep_trans; [apply Hp |].
  change (const 0 <* [1]^^219) with (const 0 <* [1]^^218 <* [1]).
  eapply evstep_trans; [apply (eat 218 (const 0) ([0;0] *> debris qs *> r)) |].
  apply evstep_refl'.
  change ([1] *> [0]^^(S 218) *> [0;0] *> debris qs *> r) with ([1] *> [0]^^219 *> [0]^^2 *> debris qs *> r).
  rewrite zeros_add. change ([0]^^220 *> [0]^^1 *> debris qs *> r) with ([0]^^220 *> [0]^^1 *> debris qs *> r).
  rewrite zeros_add. reflexivity.
Qed.

(* F18 -> F12 -> F18 : depuis toute plongee du niveau de base 1^219, Phi rend le retour PM de Phi.phi sur le mur 1^165,
   avec le contexte  0 debris qs r  (un zero explicite, puis les debris des pieces du niveau). *)
Corollary phi_boucle W' r : MurK (const 0 <* [1]^^219) W' ->
  exists qs, W' <{{A}} [1;0;0] *> r -->+ retour_g (const 0 <* [1]^^165) 7 Lphi 6 1 (debris qs *> r).
Proof.
  intros HM. destruct (plongee_219 W' r HM) as [qs H]. exists qs.
  eapply evstep_progress_trans; [exact H | apply phi].
Qed.

(* Le niveau de base 1^219 : clos (retours PM sur la grammaire posee sur 1^219) et ses plongees descendent sur 1^219. *)
Corollary niveau_219 W' Ls j n R : MurK (const 0 <* [1]^^219) W' -> PM Ls j -> 4 <= n ->
  exists K, retour_g W' 7 Ls j n R -->+ K /\
    ( (exists W'' Ls' j' k', MurK (const 0 <* [1]^^219) W'' /\ k' <= 4 /\ K = retour_g W'' 7 Ls' j' (n - k') R /\ PM Ls' j')
    \/ plongee_W (const 0 <* [1]^^219) 7 n R K ).
Proof. apply niveau_W. offset_7. Qed.

(* ---------- 8. Les listes reveillees du banc F9 font au moins cinq passages ordinaires (par calcul) ---------- *)

(* Liste a : F1 = 2^4 ++ [4; 1] (regle C1 sur 2^5 ++ [1; 0; 1; 1]) ; liste b : F1 = 2^5 ++ [1; 2; 1; 1; 0] (regle A).
   Cinq pas suffisent au budget 3p + 2 >= 16 de fond_jonction_reveil_6_pm ; le simulateur en voit plus de 200. *)
Lemma chaine_F1a_5 : chaine 5 [2; 2; 2; 2; 4; 1%nat] O [2; 2; 2; 2; 3; 1%nat; 1%nat] O.
Proof. apply chaine_fun_sound. vm_compute. reflexivity. Qed.

Lemma chaine_F1b_5 : chaine 5 [2; 2; 2; 2; 2; 1%nat; 2; 1%nat; 1%nat; O] O [2; 2; 2; 2; 2; 1%nat; O; 1%nat; 2; 1%nat; O] O.
Proof. apply chaine_fun_sound. vm_compute. reflexivity. Qed.
