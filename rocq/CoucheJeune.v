(* Machine 2 : la couche jeune recouverte (carte F4, F5, F12), 11 decembre 2026 (Fable 5.1, sous-agent, seance 5).

   Situation (bb6/invariant/resultats/couche-jeune.md ; regle de budget retiree de l'invariant, decision d'Esdras du
   11 decembre au soir) : une couche de reveil 1 (cas regulier (c, g)), au-dessus d'elle un mur jeune de p pieces 111
   (p < 5, mais p est quelconque ici), puis une couche de reveil 2 posee dessus. La couche 2 a ete posee par un reveil
   sur le mur  couche1 1^(3p) 111 0 0  (grammaire Gauche de Assemblage.v : G_couche demande W 111 0 0). Quand une plongee
   atteint le fond de la couche 2 (ReveilGeneral.fond_reveil_6, Budget.fond_rstack_11_plein), le compteur de remontee
   repart sur le mur  couche1 1^(3p) 111 ; sa jonction et les niveaux qui suivent posent des pieces de la grammaire
   (MurK) sur ce mur, et toute plongee ulterieure descend jusqu'au fond de la couche 1 : c'est la « couche jeune
   atteinte » du banc (960 + 290 + 120 + 151 chaines, aucun arret).

   Ce fichier prouve, pour la couche 1 en c = 6 (trou g <= 3, marque gelee 1 ; et marque gelee mm quelconque pour
   g = 1 et g = 3), le fond sur la couche jeune, la premiere etape de sa jonction et la forme du retour obtenu :

     fond_couche_jeune_6 : MurK (mur_reveil (W 111 0 0) L j 6 g 1^(3p) 111) W' ->
       W' <A 1 0 0 r  -->+  W 111 A> 0 1111 blocks (liste_reveil_6 L j g) 0^(3p + 5) debris qs r

   Le compte EXACT de zeros est 3p + 5, pas 3p + 2 : les p pieces du mur jeune donnent 3p zeros, la piece 111 de base de
   la couche 2 (restee sur le mur quand la couche 2 a ete mangee) en donne 3, et les deux uns du mur neuf de la couche 1
   en donnent 2. Les pieces posees ensuite sur le mur jeune (niveaux qui ont suivi le fond de la couche 2) sont dans
   debris qs ; si ce sont q pieces 111, ce sont 3q zeros de plus, contigus (fond_couche_jeune_6_111 : 3p + 5 + 3q zeros,
   ruban exact). Ce qui suivait le front 1 0 0 au debut de la plongee (r : reste du compteur mort, sortie de jonction de
   la couche 2, FondReel2.DebutComplet) est rendu tel quel.

   Jonction (budget 3p + 5 >= 5 >= 4) : la relation vide existe toujours pour liste_reveil_6 L j g (L sans chiffre nul,
   g <= 1 ou j >= 1 ; BudgetPetit.vide_liste_reveil_6) et son resultat est dans PS0 (vide_nz_PS0, nouveau) ; la
   premiere etape (Jonction.jonction) rend
     retour_k (W 111 111) 1 6 Ls' j'' (3p + 5 - k') (debris qs r),   k' <= 4, PS0 Ls'
   c'est-a-dire la forme d'un compteur de Assemblage.InvCompteur (marque 1, decalage 6, liste PS0) avec au moins
   3p + 1 zeros : au moins 4 des que p >= 1 (couche_jeune_6_retour) ; pour p = 0, entre 1 et 5 zeros (forme de
   Collision si <= 3, du compteur sinon). Pour p >= 4 (3p + 5 >= 17 >= 16), la jonction totale de Jonction.v s'applique
   (couche_jeune_6_totale : arrivee 8, moule ou debut de plongee), comme Budget.fond_jonction_reveil_6 avec p + 1 >= 5.

   Couches c = 7 (g = 1, 3) et c = 2 (g = 2) : le mur jeune  1^(3p) 111  est une suite de pieces 111 de la grammaire
   (MurK_ones), donc les enonces existants s'appliquent tels quels : fond_couche_jeune_7_1 et _7_3 (second fond de
   Budget.fond_reveil_7_1_plein, p >= 1 suffit puisque p + 1 >= 2 : compteur L ++ [j + 1] a exactement 7 zeros devant
   la relique 1^7, puis 3p + 5 - 6 = 3p - 1 zeros, non couvert plus loin) ; fond_jonction_couche_jeune_2_2 (jonction
   complete : arrivee_pm, par ReveilGeneral.fond_jonction_reveil_2_2, pour tout p).

   Ce qui n'est PAS prouve ici : le lien avec Assemblage.Ctx (le contexte  debris qs r  apres la jonction ; ce fichier
   precede Assemblage.v dans la chaine) ; la suite de la jonction pour p <= 3 au-dela de la premiere etape quand le
   compteur a moins de 4 zeros (collision avec debris qs r : c'est H_collision) ; les cas (6, 0) et (6, 2) a marque
   gelee mm <> 1 (regroupement de piles non ecrit, ReveilIrregulier.v) ; la jonction du second fond de c = 7.
   Aucune definition validee n'est modifiee ; aucun mecanisme nouveau : fond F4 (Regles.eat, Fond.plongee_debris,
   Fond.fond_debris), jonction F5 (Jonction.jonction), pieces de la grammaire (PlongeeK). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule Plongee Fond Jonction PM DefsK FermetureK PlongeeK FondReel FondReel2 FondReel3 ReveilGeneral Budget ReveilIrregulier BudgetPetit.

(* ---------- 0. Outils : suites de uns, pieces 111 ---------- *)

(* Le mur jeune  1^(3p) 111  lu comme  1^(3 (p + 1)). *)
Lemma ones_3p_111 (X : side) p : X <* [1]^^(3 * p) <* [1;1;1] = X <* [1]^^(3 * (p + 1)).
Proof.
  change (X <* [1]^^(3 * p) <* [1;1;1]) with (X <* [1]^^(3 * p) <* [1]^^3). rewrite ones_add.
  f_equal. f_equal. lia.
Qed.

Lemma ones_3p_111_3q (X : side) p q : X <* [1]^^(3 * p) <* [1;1;1] <* [1]^^(3 * q) = X <* [1]^^(3 * (p + 1 + q)).
Proof. rewrite ones_3p_111, ones_add. f_equal. f_equal. lia. Qed.

(* Une suite de pieces 111 est dans la grammaire des murs. *)
Lemma MurK_ones W q : MurK W (W <* [1]^^(3 * q)).
Proof.
  induction q as [| q IH].
  - cbn [lpow]. exact (MurK_refl W).
  - replace (3 * S q) with (3 + 3 * q) by lia. rewrite <- ones_add. exact (MurK_111 W _ IH).
Qed.

(* Les deux uns du mur neuf puis  1^(3p) 111  : le mur jeune de c = 6 est  rstack (liste_reveil_6 L j g) B 11 1^(3 (p + 1)). *)
Lemma mur_jeune_6 B L j g p : g <= 3 ->
  mur_reveil B L j 6 g <* [1]^^(3 * p) <* [1;1;1] = rstack (liste_reveil_6 L j g) B <* [1;1] <* [1]^^(3 * (p + 1)).
Proof. intros Hg. rewrite (mur_reveil_6 _ _ _ _ Hg), ones_3p_111. reflexivity. Qed.

(* ---------- 1. Le fond sur la couche jeune (c = 6), ruban exact ---------- *)

(* Mur jeune coiffe de pieces de la grammaire (ce que les niveaux qui ont suivi le fond de la couche 2 ont pose) :
   le fond est le compteur de remontee de la liste gelee de la couche 1, 3p + 5 zeros, les debris des pieces, puis r. *)
Theorem fond_couche_jeune_6 W L j g p W' : g <= 3 ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g <* [1]^^(3 * p) <* [1;1;1]) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L j g) *> [0]^^(3 * p + 5) *> debris qs *> r.
Proof.
  intros Hg HM. rewrite (mur_jeune_6 _ _ _ _ _ Hg) in HM.
  destruct (fond_rstack_11_plein (W <* [1;1;1]) (liste_reveil_6 L j g) (p + 1) W' HM) as [qs Hf].
  exists qs. intros r. replace (3 * p + 5) with (3 * (p + 1) + 2) by lia. apply Hf.
Qed.

(* Sans piece au-dessus du mur jeune : le ruban est exact (r est rendu tel quel). *)
Theorem fond_couche_jeune_6_exact W L j g p r : g <= 3 ->
  mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g <* [1]^^(3 * p) <* [1;1;1] <{{A}} [1;0;0] *> r -->+
  W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L j g) *> [0]^^(3 * p + 5) *> r.
Proof.
  intros Hg. rewrite (mur_jeune_6 _ _ _ _ _ Hg). replace (3 * p + 5) with (3 * (p + 1) + 2) by lia.
  apply fond_plein_exact.
Qed.

(* q pieces 111 posees sur le mur jeune : 3q zeros de plus, contigus (ruban exact). C'est le cas ou tous les passages
   des niveaux qui ont suivi le fond de la couche 2 sont ordinaires (Budget.chaine_g). *)
Theorem fond_couche_jeune_6_111 W L j g p q r : g <= 3 ->
  mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g <* [1]^^(3 * p) <* [1;1;1] <* [1]^^(3 * q) <{{A}} [1;0;0] *> r -->+
  W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L j g) *> [0]^^(3 * p + 5 + 3 * q) *> r.
Proof.
  intros Hg. rewrite (mur_reveil_6 _ _ _ _ Hg), ones_3p_111_3q.
  replace (3 * p + 5 + 3 * q) with (3 * (p + 1 + q) + 2) by lia.
  apply fond_plein_exact.
Qed.

(* Marque gelee mm quelconque de la couche 1 (ReveilIrregulier.mur_reveil_m), trous g = 1 et g = 3 : la liste gelee est
   L ++ [j + 2; mm]  ou  L ++ [j; 1; 1; mm]  (lectures rstack de ReveilIrregulier.v). Les trous 0 et 2 demandent un
   regroupement de piles qui n'est pas ecrit. *)
Theorem fond_couche_jeune_6_1_m mm W L j p W' :
  MurK (mur_reveil_m mm (W <* [1;1;1] <* [0;0]) L j 6 1 <* [1]^^(3 * p) <* [1;1;1]) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (L ++ [j + 2; mm]) *> [0]^^(3 * p + 5) *> debris qs *> r.
Proof.
  intros HM. rewrite mur_reveil_m_6_1, ones_3p_111 in HM.
  destruct (fond_rstack_11_plein (W <* [1;1;1]) (L ++ [j + 2; mm]) (p + 1) W' HM) as [qs Hf].
  exists qs. intros r. replace (3 * p + 5) with (3 * (p + 1) + 2) by lia. apply Hf.
Qed.

Theorem fond_couche_jeune_6_3_m mm W L j p W' :
  MurK (mur_reveil_m mm (W <* [1;1;1] <* [0;0]) L j 6 3 <* [1]^^(3 * p) <* [1;1;1]) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (L ++ [j; 1%nat; 1%nat; mm]) *> [0]^^(3 * p + 5) *> debris qs *> r.
Proof.
  intros HM. rewrite mur_reveil_m_6_3, ones_3p_111 in HM.
  destruct (fond_rstack_11_plein (W <* [1;1;1]) (L ++ [j; 1%nat; 1%nat; mm]) (p + 1) W' HM) as [qs Hf].
  exists qs. intros r. replace (3 * p + 5) with (3 * (p + 1) + 2) by lia. apply Hf.
Qed.

(* ---------- 2. La premiere etape de la jonction, et la famille du resultat ---------- *)

(* Un pas de la relation pas depuis une liste sans chiffre nul est la regle A : le resultat est dans PS0. *)
Lemma pas_nz_PS0 P k Ls' j' : nz P -> pas P k Ls' j' -> PS0 Ls'.
Proof.
  intros HP Hp. inversion Hp; subst.
  - apply PS_A, HP.
  - exfalso. apply nz_app in HP as [_ Hz]. repeat (apply nz_cons in Hz as [? Hz]). lia.
  - exfalso. apply nz_app in HP as [_ Hz]. repeat (apply nz_cons in Hz as [? Hz]). lia.
  - exfalso. apply nz_app in HP as [_ Hz]. repeat (apply nz_cons in Hz as [? Hz]). lia.
Qed.

(* Jonction.vide_nz, avec la famille du resultat : toute liste sans chiffre nul autre que [] et [1] a un premier passage
   de jonction dont le resultat est dans PS0. *)
Lemma vide_nz_PS0 Ls : nz Ls -> Ls <> [] -> Ls <> [1%nat] -> exists Ls' j', vide Ls Ls' j' /\ PS0 Ls'.
Proof.
  intros H Hne H1. destruct (exists_last Hne) as [P [v E]]. subst Ls.
  apply nz_last in H as [HP Hv].
  destruct v as [|[|k]]; [lia | |].
  - assert (HPne : P <> []) by (intros E; subst; apply H1; reflexivity).
    destruct (exists_last HPne) as [P' [a E']]. subst P. apply nz_last in HP as [HP' Ha].
    destruct a as [|a]; [lia |]. exists P', a. split.
    + rewrite <- app_assoc. apply vide_C, HP'.
    + left. apply PS_nz, HP'.
  - exists (P ++ [k]), O. split.
    + apply vide_A, pas_A, HP.
    + apply PS_A, HP.
Qed.

Lemma vide_liste_reveil_6_PS0 L j g : nz L -> (g <= 1 \/ 1 <= j) -> g <= 3 ->
  exists Ls' j'', vide (liste_reveil_6 L j g) Ls' j'' /\ PS0 Ls'.
Proof.
  intros HL Hj Hg. destruct (liste_reveil_6_nz L j g HL Hj Hg) as [Hnz Hne].
  apply vide_nz_PS0; [exact Hnz | exact Hne | apply liste_reveil_6_ne1, Hg].
Qed.

(* Depuis le compteur de remontee de la couche 1 avec n >= 4 zeros : la premiere etape de la jonction rend un compteur de
   marque 1, decalage 6, liste PS0, sur le mur W 111 111, a n - k' zeros (k' <= 4), devant le meme contexte r. *)
Theorem jonction_couche_jeune_6 B L j g n r : nz L -> (g <= 1 \/ 1 <= j) -> g <= 3 -> 4 <= n ->
  exists Ls' j'' k', k' <= 4 /\ PS0 Ls' /\
    B {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L j g) *> [0]^^n *> r -->+
    retour_k (B <* [1;1;1]) 1 6 Ls' j'' (n - k') r.
Proof.
  intros HL Hj Hg Hn. destruct (vide_liste_reveil_6_PS0 L j g HL Hj Hg) as [Ls' [j'' [Hv HP]]].
  destruct (jonction B _ Ls' j'' n r Hv Hn) as [k' [Hk' H]].
  exists Ls', j'', k'. split; [exact Hk' |]. split; [exact HP |]. rewrite retour_k_1. exact H.
Qed.

(* ---------- 3. De bout en bout : du debut de plongee sur le mur jeune au retour qui suit ---------- *)

(* Le retour qui suit la couche jeune atteinte : compteur de marque 1, decalage 6, liste PS0, sur le mur W 111 111,
   avec 3p + 5 - k' >= 3p + 1 zeros devant  debris qs r  ; au moins 4 zeros des que p >= 1. C'est la forme d'un etat de
   Assemblage.InvCompteur (si le contexte est dans Ctx), ou de Collision quand p = 0 et k' >= 2. *)
Theorem couche_jeune_6_retour W L j g p W' : nz L -> (g <= 1 \/ 1 <= j) -> g <= 3 ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g <* [1]^^(3 * p) <* [1;1;1]) W' ->
  exists qs, forall r, exists Ls' j'' k', k' <= 4 /\ PS0 Ls' /\ (1 <= p -> 4 <= 3 * p + 5 - k') /\
    W' <{{A}} [1;0;0] *> r -->+ retour_k (W <* [1;1;1] <* [1;1;1]) 1 6 Ls' j'' (3 * p + 5 - k') (debris qs *> r).
Proof.
  intros HL Hj Hg HM. destruct (fond_couche_jeune_6 W L j g p W' Hg HM) as [qs Hf].
  exists qs. intros r.
  destruct (jonction_couche_jeune_6 (W <* [1;1;1]) L j g (3 * p + 5) (debris qs *> r) HL Hj Hg ltac:(lia))
    as [Ls' [j'' [k' [Hk' [HP H]]]]].
  exists Ls', j'', k'. split; [exact Hk' |]. split; [exact HP |]. split; [lia |].
  eapply progress_trans; [apply Hf | exact H].
Qed.

(* Sans piece au-dessus du mur jeune, ruban exact : le contexte du retour est exactement r. *)
Corollary couche_jeune_6_retour_exact W L j g p r : nz L -> (g <= 1 \/ 1 <= j) -> g <= 3 ->
  exists Ls' j'' k', k' <= 4 /\ PS0 Ls' /\
    mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g <* [1]^^(3 * p) <* [1;1;1] <{{A}} [1;0;0] *> r -->+
    retour_k (W <* [1;1;1] <* [1;1;1]) 1 6 Ls' j'' (3 * p + 5 - k') r.
Proof.
  intros HL Hj Hg.
  destruct (jonction_couche_jeune_6 (W <* [1;1;1]) L j g (3 * p + 5) r HL Hj Hg ltac:(lia)) as [Ls' [j'' [k' [Hk' [HP H]]]]].
  exists Ls', j'', k'. split; [exact Hk' |]. split; [exact HP |].
  eapply progress_trans; [apply (fond_couche_jeune_6_exact W L j g p r Hg) | exact H].
Qed.

(* p >= 4 : budget 3p + 5 >= 17 >= 16, la jonction totale (Jonction.jonction_totale_nz) : retour dans le moule (au plus
   8 zeros consommes) ou debut de plongee. C'est Budget.fond_jonction_reveil_6 avec p + 1 >= 5. *)
Theorem couche_jeune_6_totale W L j g p W' r : g <= 3 -> nz L -> (g <= 1 \/ 1 <= j) -> 4 <= p ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g <* [1]^^(3 * p) <* [1;1;1]) W' ->
  exists qs K, W' <{{A}} [1;0;0] *> r -->+ K /\ arrivee 8 (3 * p + 5) (debris qs *> r) K.
Proof.
  intros Hg HL Hj Hp HM. rewrite ones_3p_111 in HM.
  destruct (fond_jonction_reveil_6 W L j g (p + 1) W' r Hg HL Hj ltac:(lia) HM) as [qs [K [HK Ha]]].
  exists qs, K. split; [exact HK |]. replace (3 * p + 5) with (3 * (p + 1) + 2) by lia. exact Ha.
Qed.

(* ---------- 4. Couches c = 7 et c = 2 : le mur jeune est une suite de pieces 111 ---------- *)

(* c = 7, g = 1 : second fond de Budget.fond_reveil_7_1_plein (p + 1 >= 2 des que p >= 1) : compteur L ++ [j + 1] a
   exactement 7 zeros devant la relique 1^7, puis 3p - 1 zeros, les debris, r. La jonction de ce second fond reste ouverte. *)
Theorem fond_couche_jeune_7_1 W L j p W' : 1 <= p ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 7 1 <* [1]^^(3 * p) <* [1;1;1]) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (L ++ [j + 1]) *> [0]^^7 *> [1]^^7 *> [0]^^(3 * p + 5 - 6) *> debris qs *> r.
Proof.
  intros Hp HM. rewrite ones_3p_111 in HM.
  destruct (fond_reveil_7_1_plein W L j (p + 1) W' ltac:(lia) HM) as [qs Hf].
  exists qs. intros r. replace (3 * p + 5 - 6) with (3 * (p + 1) + 2 - 6) by lia. apply Hf.
Qed.

Theorem fond_couche_jeune_7_3 W L j p W' : 1 <= p ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 7 3 <* [1]^^(3 * p) <* [1;1;1]) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (L ++ [j; 1%nat; O]) *> [0]^^7 *> [1]^^7 *> [0]^^(3 * p + 5 - 6) *> debris qs *> r.
Proof.
  intros Hp HM. rewrite ones_3p_111 in HM.
  destruct (fond_reveil_7_3_plein W L j (p + 1) W' ltac:(lia) HM) as [qs Hf].
  exists qs. intros r. replace (3 * p + 5 - 6) with (3 * (p + 1) + 2 - 6) by lia. apply Hf.
Qed.

(* c = 2, g = 2 : le mur jeune  1^(3p) 111  est  111 1^(3p)  (pieces 111 de la grammaire sur le mur neuf grandi d'une
   piece) : ReveilGeneral.fond_jonction_reveil_2_2 s'applique a tout debut de plongee de DebutComplet, pour tout p :
   jonction complete (arrivee_pm : retour PM sur un mur de la grammaire posee sur W 111, ou debut de plongee). *)
Lemma mur_jeune_2_2 X p : X <* [1]^^(3 * p) <* [1;1;1] = X <* [1;1;1] <* [1]^^(3 * p).
Proof.
  rewrite ones_3p_111. change (X <* [1;1;1] <* [1]^^(3 * p)) with (X <* [1]^^3 <* [1]^^(3 * p)). rewrite ones_add.
  f_equal. f_equal. lia.
Qed.

Theorem fond_jonction_couche_jeune_2_2 W L j p W' c n R r : nz L -> 1 <= j ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 2 2 <* [1]^^(3 * p) <* [1;1;1]) W' -> DebutComplet c n R r ->
  exists qs r' K, r = [1;0;0] *> r' /\ W' <{{A}} r -->+ K /\ arrivee_pm (W <* [1;1;1]) 5 (debris qs *> r') K.
Proof.
  intros HL Hj HM HD. rewrite mur_jeune_2_2 in HM.
  apply (fond_jonction_reveil_2_2 W L j W' c n R r HL Hj); [| exact HD].
  exact (MurK_trans _ _ _ (MurK_ones _ p) HM).
Qed.
