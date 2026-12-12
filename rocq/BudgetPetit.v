(* Machine 2 : le budget des petits p (carte F5, F13, F22), 11 decembre 2026 (Fable 5.1, sous-agent).

   Question (banc de la nuit du 10 au 11 decembre, bb6/invariant/resultats/banc-budget.md) : dans la realite, la liste
   reveillee fait souvent MOINS de cinq passages ordinaires avant de mourir (226 vrais reveils des passages 2 a 6 :
   p = 0 pour 102 d'entre eux, p = 1 pour 20). Les listes en cause sont  [1; 0] T0  (fin de niveau F2b tout de suite),
   [0] T0  (bloc vide en tete, F2a tout de suite) et  [2; 0; 1; 1] T0  (un passage, puis bloc vide en tete). La regle
   « au moins 5 pieces 111 au-dessus de toute couche recouverte » de INVARIANT.md (section 6.1) ne peut donc pas etre
   la bonne : il faut savoir ce que devient le fond quand le mur neuf n'a que 3p + 2 uns, p < 5.

   Reponse (prouvee ici, c = 6 pour le compteur heurte, toute queue cF de la liste gelee) : quand la liste reveillee
   meurt par une fin de niveau, elle plonge sur son propre mur neuf  mur_reveil 1^(3p)  (aucune piece marquee : p
   passages ordinaires seulement), et le fond est EXACT (fond_plein_exact : plus de debris existentiels) :

     W 111 A> 0 1111 blocks (liste_reveil_6 L' j' g) 0^(3p + 2) RESTE

   ou RESTE est ce que la fin de niveau a laisse :
   - mort par bloc vide en tete, liste  0 :: []  (reveil_p_vide) : RESTE = 1^(cF + 3 jY + 4) 0^(n - k) r ;
   - mort par bloc vide en tete, liste  0 :: S y' :: Y'  (reveil_p_bloc) : RESTE = 1^(3 y' + 7) blocks Y' 0 1^(cF + 3 jY)
     0^(n - k) r, c'est-a-dire une liste gelee a marque fondue  1^(3 (y' + 2) + 1)  (reste_vide de INVARIANT.md) ;
   - mort par  [1; 0] T0  avec cF = 6 (reveil_p_10_6) : le fond a 3p + 6 zeros, puis le vestige  1^6 0 1^7  (carte F8).

   Consequences :
   1. p = 0 et liste reveillee [0] (reveil_0_vide_6, _7, _2) : le fond est LITTERALEMENT un retour au mur de la famille :
      retour_g (W 111) 7 (liste_reveil_6 L' j' g ++ [0]) 1 (n - k) r  pour cF = 6 (decalage 7, queue T1), decalage 2 et
      queue T3 pour cF = 7, decalage 6 et queue T0 pour cF = 2 ; la liste est dans PM (liste_reveil_6_0_PM) : aucune
      jonction n'est necessaire, le budget est herite du compteur mort (ses n zeros), et FermetureK.fermeture_pm_complete
      s'applique des que n - k >= 4 (reveil_0_vide_6_pm). C'est le cas le plus frequent de la realite ([0] T0 : 40 reveils).
   2. p >= 1 et mort par bloc vide (reveil_p_bloc_jonction) : 3p + 2 >= 5 zeros, le premier pas de la jonction
      (Jonction.jonction, 4 zeros) est servi : retour  retour_g (W 111 111) 6 Ls' j'' (3p + 2 - k')  devant la liste
      gelee  1^(3 y' + 7) blocks Y' 0 1^(cF + 3 jY)  : c'est la configuration d'un reveil (ReveilIrregulier.reveil_m,
      marque fondue y' + 2) si le trou 3p + 2 - k' est <= 3, ou un passage ordinaire de plus s'il vaut 4 ou 5.
   3. Mort par [1; 0] T0 : 3p + 6 >= 6 zeros, le premier pas de la jonction est servi, puis le compteur est devant le
      vestige  1^6 0 1^7  : collision F8 (banc seulement). Ce n'est pas prouve plus loin.

   Ce qui n'est PAS prouve ici : la suite du cas 2 (reveil a trou <= 3 : c'est reveil_m, mais la liste Ls' doit etre dans
   la relation coll, et le trou 4 ou 5 demande un passage de plus) ; le cas 3 au-dela du premier pas de jonction (F8) ;
   p >= 1 avec liste reveillee [0] (3p + 2 zeros puis 1^(cF + 3 jY + 4) : non vu dans la realite) ; c = 7 et c = 2 pour le
   compteur heurte (murs neufs d'une autre forme : ReveilGeneral.fond_reveil_7_1, fond_jonction_reveil_2_2).
   Aucune definition validee n'est modifiee ; aucun mecanisme nouveau : les fins de niveau sont F2a et F2b, le fond est
   F4 (Fond.plongee_debris, fond_debris), la relecture litterale est celle de Collision6 (F7). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Fond Jonction PM FermetureK ReveilGeneral Budget.

(* ---------- 0. Outils ---------- *)

Lemma ones_add_r a b (X : side) : [1]^^a *> [1]^^b *> X = [1]^^(a + b) *> X.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

(* La liste gelee d'un reveil c = 6 n'est jamais [1] (elle finit par j + 3, ou a au moins deux chiffres). *)
Lemma liste_reveil_6_ne1 L j g : g <= 3 -> liste_reveil_6 L j g <> [1%nat].
Proof.
  intros Hg E.
  destruct g as [|[|[|[|g]]]]; [| | | | lia]; cbn [liste_reveil_6] in E; destruct L as [|x L1]; cbn in E;
    try discriminate; try (injection E as E1 E2; apply app_eq_nil in E2 as [_ E3]; discriminate).
  injection E as E. lia.
Qed.

(* ---------- 1. Le fond sous un mur neuf plein (aucune piece marquee) : ruban exact ---------- *)

(* Depuis un debut de plongee sur le mur neuf  rstack L'' (B' 0 0) 1 1 1^(3p)  (le mur de reveil prolonge par p passages
   ordinaires, aucune piece marquee), la plongee mange les 3p + 2 uns (Regles.eat), traverse la liste gelee
   (Fond.plongee_debris) et touche le fond (Fond.fond_debris) : compteur de remontee de liste L'', 3p + 2 zeros, puis
   EXACTEMENT ce qui suivait le front  1 0 0. C'est Budget.fond_rstack_11_plein sans les debris existentiels. *)
Theorem fond_plein_exact B' L'' p r :
  rstack L'' (B' <* [0;0]) <* [1;1] <* [1]^^(3 * p) <{{A}} [1;0;0] *> r -->+
  B' {{A}}> [0;1;1;1;1] *> blocks L'' *> [0]^^(3 * p + 2) *> r.
Proof.
  rewrite mur_11_plein.
  eapply evstep_progress_trans; [apply (eat (3 * p + 1) (rstack L'' (B' <* [0;0])) ([0;0] *> r)) |].
  replace ([1] *> [0]^^(S (3 * p + 1)) *> [0;0] *> r) with ([1] *> [0;0] *> [0]^^(3 * p + 2) *> r).
  2: { change ([0;0] *> [0]^^(3 * p + 2) *> r) with ([0]^^2 *> [0]^^(3 * p + 2) *> r).
       change ([0]^^(S (3 * p + 1)) *> [0;0] *> r) with ([0]^^(S (3 * p + 1)) *> [0]^^2 *> r).
       rewrite !zeros_add. do 3 f_equal. lia. }
  eapply evstep_progress_trans; [apply plongee_debris |]. apply fond_debris.
Qed.

(* ---------- 2. Les deux fins de niveau par bloc vide en tete, ruban exact ---------- *)

Lemma blocks_0S y' Y' (X : side) :
  blocks (O :: S y' :: Y') *> X = [0;0] *> [1]^^(S (3 * y' + 2)) *> blocks Y' *> X.
Proof. rewrite blocks_cons, blocks_S. replace (3 * y' + 3) with (S (3 * y' + 2)) by lia. reflexivity. Qed.

(* Liste  0 :: S y' :: Y'  : la tete arrive en A au sommet du mur, le ruban droit est  1 0 0 1111 1^(3 y' + 3) blocks Y' queue. *)
Lemma bloc_vide_tete_bloc Wn c y' Y' jY n R :
  retour_g Wn c (O :: S y' :: Y') jY n R -->+
  Wn <{{A}} [1;0;0;1;1;1;1] *> [1]^^(S (3 * y' + 2)) *> blocks Y' *> qz c jY n R.
Proof. unfold retour_g. rewrite blocks_0S. apply bloc_vide_tete. Qed.

(* Liste  [0]  : le ruban droit est  1 0 0 1111 1^(c + 3 jY) 0^n R  (la queue suit directement le bloc vide). *)
Lemma bloc_vide_tete_vide Wn c (Hc : offset c) jY n R :
  retour_g Wn c [O] jY n R -->+
  Wn <{{A}} [1;0;0;1;1;1;1] *> [1]^^(c + 3 * jY) *> [0]^^n *> R.
Proof.
  destruct (offset_pos c Hc) as [c' Ec].
  change (retour_g Wn c [O] jY n R) with (Wn {{A}}> [0;1;1;1;1;0;0] *> [1]^^(c + 3 * jY) *> [0]^^n *> R).
  replace (c + 3 * jY) with (S (c' + 3 * jY)) by lia.
  apply bloc_vide_tete.
Qed.

(* ---------- 3. Le reveil suivi de p passages ordinaires : retour sur le mur neuf plein ---------- *)

(* Depuis le passage de collision (ReveilGeneral.reveil_general, c = 6, trou g <= 3) : la liste reveillee F1 fait ses p
   passages (Budget.chaine_g), et le mur neuf est  rstack (liste_reveil_6 L' j' g) (W 111 0 0) 1 1 1^(3p). *)
Lemma reveil_chaine W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) p Lp jp n r :
  pas F' 0 F1 0 -> chaine p F1 0 Lp jp -> 4 + 4 * p <= n ->
  exists k, k <= 4 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
    retour_g (rstack (liste_reveil_6 L' j' g) (W <* [1;1;1] <* [0;0]) <* [1;1] <* [1]^^(3 * p)) cF Lp jp (n - k) r.
Proof.
  intros Hp Hch Hn.
  destruct (reveil_general W 6 g ltac:(regulier_6) L j L' j' Hc F' F1 cF HcF n r Hp ltac:(lia)) as [k1 [Hk1 H1]].
  destruct (chaine_g cF HcF p F1 0 Lp jp Hch (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' 6 g) (n - k1) r ltac:(lia))
    as [k2 [Hk2 H2]].
  exists (k1 + k2). split; [lia |].
  eapply progress_evstep_trans; [apply H1 |]. replace (n - (k1 + k2)) with (n - k1 - k2) by lia.
  rewrite (mur_reveil_6 _ _ _ _ Hg) in H2 |- *. exact H2.
Qed.

(* ---------- 4. Les trois morts a petit p, et leur fond exact ---------- *)

(* Mort par bloc vide en tete, liste  [0]  (dans la realite : liste gelee [] T0 reveillee, p = 0) : le fond a 3p + 2 zeros
   puis  1^(cF + 3 jY + 4)  puis les n - k zeros du compteur mort et son contexte. *)
Theorem reveil_p_vide W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) p jY n r :
  pas F' 0 F1 0 -> chaine p F1 0 [O] jY -> 4 + 4 * p <= n ->
  exists k, k <= 4 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L' j' g) *> [0]^^(3 * p + 2) *>
      [1]^^(cF + 3 * jY + 4) *> [0]^^(n - k) *> r.
Proof.
  intros Hp Hch Hn.
  destruct (reveil_chaine W g Hg L j L' j' Hc F' F1 cF HcF p [O] jY n r Hp Hch Hn) as [k [Hk H1]].
  exists k. split; [exact Hk |].
  eapply progress_evstep_trans; [apply H1 |]. apply progress_evstep.
  eapply progress_evstep_trans; [apply (bloc_vide_tete_vide _ cF HcF) |]. apply progress_evstep.
  replace (cF + 3 * jY + 4) with (4 + (cF + 3 * jY)) by lia. rewrite <- (ones_add_r 4 (cF + 3 * jY)).
  apply (fond_plein_exact (W <* [1;1;1]) (liste_reveil_6 L' j' g) p ([1]^^4 *> [1]^^(cF + 3 * jY) *> [0]^^(n - k) *> r)).
Qed.

(* Mort par bloc vide en tete, liste  0 :: S y' :: Y'  (dans la realite : [2; 0; 1; 1] T0 reveillee, p = 1, puis
   0 :: 1 :: X'') : le fond a 3p + 2 zeros puis la liste gelee a marque fondue  1^(3 y' + 7) blocks Y' 0 1^(cF + 3 jY). *)
Theorem reveil_p_bloc W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) p y' Y' jY n r :
  pas F' 0 F1 0 -> chaine p F1 0 (O :: S y' :: Y') jY -> 4 + 4 * p <= n ->
  exists k, k <= 4 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L' j' g) *> [0]^^(3 * p + 2) *>
      [1]^^(3 * y' + 7) *> blocks Y' *> [0] *> [1]^^(cF + 3 * jY) *> [0]^^(n - k) *> r.
Proof.
  intros Hp Hch Hn.
  destruct (reveil_chaine W g Hg L j L' j' Hc F' F1 cF HcF p (O :: S y' :: Y') jY n r Hp Hch Hn) as [k [Hk H1]].
  exists k. split; [exact Hk |].
  eapply progress_evstep_trans; [apply H1 |]. apply progress_evstep.
  eapply progress_evstep_trans; [apply bloc_vide_tete_bloc |]. apply progress_evstep.
  replace (3 * y' + 7) with (4 + S (3 * y' + 2)) by lia. rewrite <- (ones_add_r 4 (S (3 * y' + 2))).
  unfold qz.
  apply (fond_plein_exact (W <* [1;1;1]) (liste_reveil_6 L' j' g) p
    ([1]^^4 *> [1]^^(S (3 * y' + 2)) *> blocks Y' *> [0] *> [1]^^(cF + 3 * jY) *> [0]^^(n - k) *> r)).
Qed.

(* Mort par  [1; 0] T0  avec cF = 6 (dans la realite : liste gelee [1] T0 reveillee, p = 0 ; 28 reveils) : la fin de
   niveau lit exactement 4 zeros (Plongee.fin_niveau_10_g) et laisse  0^6 1^6 0 1^7  ; le fond a 3p + 6 zeros puis le
   vestige  1^6 0 1^7  (carte F8). *)
Theorem reveil_p_10_6 W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 p n r :
  pas F' 0 F1 0 -> chaine p F1 0 [1%nat; O] O -> 8 + 4 * p <= n ->
  exists k, k <= 8 + 4 * p /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^6 *> [0]^^n *> r) -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L' j' g) *> [0]^^(3 * p + 6) *>
      [1]^^6 *> [0] *> [1]^^7 *> [0]^^(n - k) *> r.
Proof.
  intros Hp Hch Hn.
  destruct (reveil_chaine W g Hg L j L' j' Hc F' F1 6 ltac:(offset_6) p [1%nat; O] O n r Hp Hch ltac:(lia))
    as [k [Hk H1]].
  exists (k + 4). split; [lia |].
  eapply progress_evstep_trans; [apply H1 |]. apply progress_evstep.
  eapply progress_evstep_trans; [apply (fin_niveau_10_g _ (n - k) r ltac:(lia)) |]. apply progress_evstep.
  replace (n - k - 4) with (n - (k + 4)) by lia.
  replace (3 * p + 6) with (3 * p + 2 + 4) by lia. rewrite <- (zeros_add (3 * p + 2) 4).
  apply (fond_plein_exact (W <* [1;1;1]) (liste_reveil_6 L' j' g) p
    ([0]^^4 *> [1]^^6 *> [0] *> [1]^^7 *> [0]^^(n - (k + 4)) *> r)).
Qed.

(* ---------- 5. p = 0, liste reveillee [0] : le fond est litteralement un retour au mur de la famille ---------- *)

(* La liste gelee [] T0 a un passage : [] T0 -> [0] T0 (regle A). *)
Lemma pas_vide_0 : pas [] 0 [O] 0.
Proof. apply (pas_A [] 0). constructor. Qed.

(* cF = 6 : le fond  blocks L'' 0 0 1^10 0^(n - k) r  est le retour  retour_g (W 111) 7 (L'' ++ [0]) 1 (n - k) r
   (decalage 7, queue T1 : 7 + 3 = 10). *)
Corollary reveil_0_vide_6 W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') n r : 4 <= n ->
  exists k, k <= 4 /\
    retour_g W 6 L j g ([1]^^7 *> [0] *> [1]^^6 *> [0]^^n *> r) -->+
    retour_g (W <* [1;1;1]) 7 (liste_reveil_6 L' j' g ++ [O]) 1 (n - k) r.
Proof.
  intros Hn.
  destruct (reveil_p_vide W g Hg L j L' j' Hc [] [O] 6 ltac:(offset_6) 0 0 n r pas_vide_0 (chaine_0 _ _) ltac:(lia))
    as [k [Hk H]].
  exists k. split; [lia |]. unfold retour_g. rewrite blocks_app_r. exact H.
Qed.

(* cF = 7 : 1^11 = 1^(2 + 3 x 3) : decalage 2, queue T3. *)
Corollary reveil_0_vide_7 W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') n r : 4 <= n ->
  exists k, k <= 4 /\
    retour_g W 6 L j g ([1]^^7 *> [0] *> [1]^^7 *> [0]^^n *> r) -->+
    retour_g (W <* [1;1;1]) 2 (liste_reveil_6 L' j' g ++ [O]) 3 (n - k) r.
Proof.
  intros Hn.
  destruct (reveil_p_vide W g Hg L j L' j' Hc [] [O] 7 ltac:(offset_7) 0 0 n r pas_vide_0 (chaine_0 _ _) ltac:(lia))
    as [k [Hk H]].
  exists k. split; [lia |]. unfold retour_g. rewrite blocks_app_r. exact H.
Qed.

(* cF = 2 : 1^6 : decalage 6, queue T0. *)
Corollary reveil_0_vide_2 W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') n r : 4 <= n ->
  exists k, k <= 4 /\
    retour_g W 6 L j g ([1]^^7 *> [0] *> [1]^^2 *> [0]^^n *> r) -->+
    retour_g (W <* [1;1;1]) 6 (liste_reveil_6 L' j' g ++ [O]) 0 (n - k) r.
Proof.
  intros Hn.
  destruct (reveil_p_vide W g Hg L j L' j' Hc [] [O] 2 ltac:(right; right; reflexivity) 0 0 n r pas_vide_0 (chaine_0 _ _)
    ltac:(lia)) as [k [Hk H]].
  exists k. split; [lia |]. unfold retour_g. rewrite blocks_app_r. exact H.
Qed.

(* La liste  liste_reveil_6 L j g ++ [0]  est dans la famille PM (un bloc vide final apres une liste sans bloc vide). *)
Lemma liste_reveil_6_0_PM L j g jj : nz L -> (g <= 1 \/ 1 <= j) -> g <= 3 -> PM (liste_reveil_6 L j g ++ [O]) jj.
Proof.
  intros HL Hj Hg. destruct (liste_reveil_6_nz L j g HL Hj Hg) as [Hnz Hne].
  unfold PM. apply PS_intro; [exact Hnz | apply PR_sub, PS_nil | intros _; exact Hne].
Qed.

(* Le cas le plus frequent de la realite, de bout en bout : collision c = 6 avec la liste gelee [] T0 de decalage 6,
   reveil de [0] T0, plongee immediate, fond, et le fond est un retour PM de decalage 7 avec n - k >= 4 zeros : la
   fermeture de la famille (FermetureK.fermeture_pm_complete) reprend sans jonction. Budget herite du compteur mort. *)
Corollary reveil_0_vide_6_pm W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') n r : nz L' -> (g <= 1 \/ 1 <= j') -> 8 <= n ->
  exists k, k <= 4 /\
    retour_g W 6 L j g ([1]^^7 *> [0] *> [1]^^6 *> [0]^^n *> r) -->+
    retour_g (W <* [1;1;1]) 7 (liste_reveil_6 L' j' g ++ [O]) 1 (n - k) r
    /\ PM (liste_reveil_6 L' j' g ++ [O]) 1 /\ 4 <= n - k.
Proof.
  intros HL' Hj Hn. destruct (reveil_0_vide_6 W g Hg L j L' j' Hc n r ltac:(lia)) as [k [Hk H]].
  exists k. split; [exact Hk |]. split; [exact H |]. split; [apply liste_reveil_6_0_PM; assumption | lia].
Qed.

(* ---------- 6. p >= 1, mort par bloc vide : le premier pas de la jonction est servi ---------- *)

(* 3p + 2 >= 5 zeros : Jonction.jonction (4 zeros) rend un retour de decalage 6 sur W 111 111, liste Ls' (relation vide),
   devant la liste gelee  1^(3 y' + 7) blocks Y' 0 1^(cF + 3 jY), a 3p + 2 - k' zeros (k' <= 4). Pour p = 1 : trou 1 a 5. *)
Corollary reveil_p_bloc_jonction W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) p y' Y' jY n r
  Ls' j'' :
  pas F' 0 F1 0 -> chaine p F1 0 (O :: S y' :: Y') jY -> 4 + 4 * p <= n -> 1 <= p ->
  vide (liste_reveil_6 L' j' g) Ls' j'' ->
  exists k k', k <= 4 + 4 * p /\ k' <= 4 /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
    retour_g (W <* [1;1;1] <* [1;1;1]) 6 Ls' j'' (3 * p + 2 - k')
      ([1]^^(3 * y' + 7) *> blocks Y' *> [0] *> [1]^^(cF + 3 * jY) *> [0]^^(n - k) *> r).
Proof.
  intros Hp Hch Hn Hp1 Hv.
  destruct (reveil_p_bloc W g Hg L j L' j' Hc F' F1 cF HcF p y' Y' jY n r Hp Hch Hn) as [k [Hk H1]].
  destruct (jonction (W <* [1;1;1]) (liste_reveil_6 L' j' g) Ls' j'' (3 * p + 2)
    ([1]^^(3 * y' + 7) *> blocks Y' *> [0] *> [1]^^(cF + 3 * jY) *> [0]^^(n - k) *> r) Hv ltac:(lia)) as [k' [Hk' H2]].
  exists k, k'. split; [exact Hk |]. split; [exact Hk' |].
  eapply progress_evstep_trans; [apply H1 |]. apply progress_evstep. exact H2.
Qed.

(* La relation vide existe toujours pour la liste gelee d'un reveil c = 6 (sans chiffre nul, non vide, differente de [1]). *)
Lemma vide_liste_reveil_6 L j g : nz L -> (g <= 1 \/ 1 <= j) -> g <= 3 ->
  exists Ls' j'', vide (liste_reveil_6 L j g) Ls' j''.
Proof.
  intros HL Hj Hg. destruct (liste_reveil_6_nz L j g HL Hj Hg) as [Hnz Hne].
  apply vide_nz; [exact Hnz | exact Hne | apply liste_reveil_6_ne1, Hg].
Qed.

(* ---------- 7. Les listes reveillees de la realite, par calcul ---------- *)

(* [2; 0; 1; 1] T0 : un passage ordinaire (regle B : la sous-liste [1; 1] T0 passe en [2; 1; 0] T0), puis
   0 :: 1 :: [2; 1; 0]  T0 : bloc vide en tete. *)
Lemma chaine_2011 : chaine 1 [2; O; 1%nat; 1%nat] O (O :: S O :: [2; 1%nat; O]) O.
Proof. apply chaine_fun_sound. vm_compute. reflexivity. Qed.

(* [1; 0] T0 et [0] T0 : aucun passage (chaine_0) ; leurs listes gelees : [1] T0 et [] T0 (regle A). *)
Lemma pas_1_10 : pas [1%nat] 0 [1%nat; O] 0.
Proof. apply (pas_A [1%nat] 0). apply nz_cons. split; [lia | constructor]. Qed.

(* La liste [2; 0; 1; 1] T0 reveillee (liste gelee [2; 0; 1] T1 ? non : c'est la regle B qui la produit ; on prend ici
   la forme generale  pas F' 0 [2; 0; 1; 1] 0  en hypothese) : fond a 5 zeros puis la liste gelee  1^7 0 1^6 0 111 0 0 1^cF. *)
Corollary reveil_2011 W g (Hg : g <= 3) L j L' j' (Hc : coll L j L' j') F' cF (HcF : offset cF) n r :
  pas F' 0 [2; O; 1%nat; 1%nat] 0 -> 8 <= n ->
  exists k, k <= 8 /\
    retour_g W 6 L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L' j' g) *> [0]^^5 *>
      [1]^^7 *> blocks [2; 1%nat; O] *> [0] *> [1]^^cF *> [0]^^(n - k) *> r.
Proof.
  intros Hp Hn.
  destruct (reveil_p_bloc W g Hg L j L' j' Hc F' [2; O; 1%nat; 1%nat] cF HcF 1 0 [2; 1%nat; O] 0 n r Hp chaine_2011
    ltac:(lia)) as [k [Hk H]].
  exists k. split; [lia |]. replace (cF + 3 * 0) with cF in H by lia. exact H.
Qed.
