(* Machine 2 : la fleche du passage (carte F18 ; hypothese H_F18_passage d'Assemblage.v), 12 decembre 2026,
   seance 7 (Claude Fable 5.1).

   Enonce vise :  forall c, InvCompteur c -> exists c', c -->+ c' /\ (Inv c' \/ Collision c' \/ Plongee c').

   Ce qui est assemble ici, sans toucher aux definitions d'Assemblage.v :
   1. La liste : FermetureK / PlongeeK (fermeture_kp pour la marque k >= 2, fermeture_pm_kp pour la marque 1 et une
      liste de PM, FondReel.debut_bloc_vide pour la marque 1 et un bloc vide en tete). Un passage mene a un retour
      ordinaire (liste PM, mur MurK W W', k' <= 4 zeros consommes, contexte R intact) ou a un debut de plongee sur W
      (FondReel.DebutPlongee).
   2. La gauche : un mur MurK pose sur un mur Gauche est Gauche (Gauche_MurK : les pieces 111, mur_k, mur_pont sont
      exactement les pieces de PlongeeK.piece).
   3. Le contexte : R n'est pas lu par le passage ; seuls des zeros de tete sont consommes. Avec n' = n - k' >= 4 :
      Ctx n' R (PhiObstacle.Ctx_moins_k). Avec 1 <= n' <= 3 : Collision, Ctx (S n') R (Ctx_moins_k, S n' >= 2).
      Avec n' = 0 (n = 4, k' = 4) : Collision demande Ctx 1 R, qui ne suit pas de Ctx 4 R en general. Le lemme
      Ctx_4_1 dit exactement quand : Ctx 4 R donne Ctx 1 R, SAUF si R = 11 w' avec CtxW w' (queue morte 11 derriere
      deux zeros, R_queue m = 0). Dans ce cas la queue vivante touche la queue morte : on relit la queue
      (c = 6 -> c = 2 et j + 2 ; c = 7 -> c = 6 et j + 1 ; c = 2 et j >= 1 -> c = 7 et j - 1 : retour_g_11), et l'etat
      est une Collision a g = 0 avec Ctx 1 (w') (ajouter un zero devant un contexte en garde un : CtxW_plus).
      Banc : bb6/invariant/budget/ctx_coin_g0.py (la relecture est bien ce que fait la vraie machine).
   4. Le coin restant : c = 2, j = 0, n = 4, k' = 4, R = 11 w' : la queue 11 et la queue morte 11 forment 1111, qui
      n'est pas une queue. L'etat est  retour_g W' 2 L' 0 0 (11 w')  (predicat Coin ci-dessous). Quand la liste L'
      finit par un bloc x + 2 puis un bloc vide (ce que donne la regle A avec j = 0), le bloc x + 2 se relit comme
      une queue c = 6 T_x a deux zeros de l'obstacle 1111 w' : Collision (coin_x2 ; banc : L = [3] et [2; 1]).
      Pour les autres listes (par exemple L' = [1; 0], banc : lecture AUTRE puis retour), rien n'est prouve ici.

   Resultat : passage_P_coin (sans hypothese) : depuis InvCompteur, la machine atteint Inv, Collision, Plongee ou
   Coin. Dans la section, l'hypothese H_coin (le coin mene a P) donne passage_P, l'enonce exact de H_F18_passage.

   AVERTISSEMENT (constat du 12 decembre, banc du parent, simulateur independant) : Assemblage.Inv tel qu'il est
   defini contient des configurations qui s'ARRETENT (par exemple retour_k (const 0 <* 111) 1 6 [3; 0] 0 4 R avec
   R = 1111 0 1^7 0 11 0 111 0 ..., Ctx 4 R vraie, arret au pas 335). La fleche du passage prouvee ici reste vraie
   (elle ne lit pas R et ne fait que de la comptabilite), mais la fermeture de P (et donc H_collision, et toute
   hypothese du type H_coin) est fausse avec le Ctx actuel : Ctx doit etre resserre avant d'aller plus loin. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles PM DefsK FermetureK PlongeeK FondReel FondReel2 Assemblage PhiObstacle.

(* ---------- 1. La gauche : MurK conserve Gauche ---------- *)

Lemma Gauche_MurK W W' : MurK W W' -> Gauche W -> Gauche W'.
Proof.
  intros H HG. induction H as [| V HV IH | V m HV IH | V m HV IH].
  - exact HG.
  - exact (G_piece V P111 IH).
  - exact (G_piece V (Pk m) IH).
  - exact (G_piece V (Ppont m) IH).
Qed.

(* ---------- 2. Le contexte : ajouter un zero devant ---------- *)

Lemma Image_app a w : Image a -> Image w -> Image (a ++ w).
Proof.
  intros Ha Hw. induction Ha as [| a' Ha' IH | m a' Ha' IH].
  - exact Hw.
  - exact (Im_zero _ IH).
  - repeat rewrite <- app_assoc. exact (Im_ilot m (a' ++ w) IH).
Qed.

Lemma CtxW_image_prefix a w : Image a -> CtxW w -> CtxW (a ++ w).
Proof.
  intros Ha [w' Hw' | a' b w' Ha' Hb Hw'].
  - apply C_fin, Image_app; assumption.
  - rewrite app_assoc. exact (C_suite (a ++ a') b w' (Image_app a a' Ha Ha') Hb Hw').
Qed.

Lemma CtxW_plus u : CtxW u -> CtxW (0 :: u).
Proof. intros H. exact (CtxW_image_prefix [0] u (Im_zero [] Im_vide) H). Qed.

Lemma Ctx_plus n R : Ctx n R -> Ctx (S n) R.
Proof. intros [w [Hw E]]. exists w. split; [| exact E]. cbn [lpow app]. apply CtxW_plus. exact Hw. Qed.

(* ---------- 3. Ctx 4 R donne Ctx 1 R, sauf devant une queue morte 11 ---------- *)

Lemma CtxW_inv u : CtxW u -> Image u \/ exists a b w', Image a /\ Reste b /\ CtxW w' /\ u = a ++ b ++ w'.
Proof. intros [w Hw | a b w Ha Hb Hw]; [left; exact Hw | right; exists a; exists b; exists w; auto]. Qed.

Lemma Image_cons0 a : Image (0 :: a) -> Image a \/ exists m w, a = [1]^^(3 * S m) ++ w /\ Image w.
Proof.
  intros H. inversion H as [| a' Ha' E | m w Hw E]; clear H.
  - left. exact Ha'.
  - right. exists m. exists w. split; [| exact Hw].
    try rewrite <- E. rewrite lpow1_3S. replace (m + S (m + S (m + 0))) with (2 + 3 * m) by lia. reflexivity.
Qed.

(* Le mot  0 q w'  (une queue q derriere un seul zero) est un contexte, sauf si q = 11. *)
Lemma CtxW_0_queue q w' : Queue q -> CtxW w' -> CtxW (0 :: q ++ w') \/ q = [1;1].
Proof.
  intros Hq Hw'. destruct Hq as [j | j | j].
  - left. replace (6 + 3 * j) with (3 * S (S j)) by lia.
    assert (H := CtxW_image_prefix _ w' (Im_ilot (S j) [] Im_vide) Hw').
    rewrite app_nil_r, <- app_assoc in H. exact H.
  - left. replace (7 + 3 * j) with (3 + (4 + 3 * j)) by lia. rewrite lpow_add, <- app_assoc.
    assert (HR : Reste ([1]^^(4 + 3 * j))).
    { destruct j as [| j']; [exact R_j4 |].
      replace (4 + 3 * S j') with (5 + (2 + 3 * j')) by lia. exact (R_j5 (2 + 3 * j')). }
    exact (C_suite ([0] ++ [1]^^(3 * S 0) ++ []) _ w' (Im_ilot 0 [] Im_vide) HR Hw').
  - destruct j as [| j'].
    + right. reflexivity.
    + left. replace (2 + 3 * S j') with (3 * j' + 5) by lia. rewrite lpow_add, <- app_assoc.
      apply (C_suite ([0] ++ [1]^^(3 * j')) ([1]^^5) w'); [| exact (R_j5 0) | exact Hw'].
      destruct j' as [| j''].
      * exact (Im_zero [] Im_vide).
      * assert (H := Im_ilot j'' [] Im_vide). rewrite app_nil_r in H. exact H.
Qed.

Ltac zero_un_contradiction E :=
  first [ discriminate E
        | rewrite <- app_assoc in E; rewrite lpow1_3S in E; discriminate E
        | rewrite lpow1_3S in E; discriminate E ].

Lemma Ctx_4_1 R : Ctx 4 R -> Ctx 1 R \/ exists w', CtxW w' /\ R = [1;1] *> w' *> const 0.
Proof.
  intros [w [Hw E]]. cbn [lpow app] in Hw.
  destruct (CtxW_inv _ Hw) as [Hu | [a [b [w' [Ha [Hb [Hw' Eu]]]]]]].
  - destruct (Image_cons0 _ Hu) as [Hu1 | [m [v [Ev _]]]]; [| zero_un_contradiction Ev].
    destruct (Image_cons0 _ Hu1) as [Hu2 | [m [v [Ev _]]]]; [| zero_un_contradiction Ev].
    destruct (Image_cons0 _ Hu2) as [Hu3 | [m [v [Ev _]]]]; [| zero_un_contradiction Ev].
    left. exists w. split; [exact (C_fin _ Hu3) | exact E].
  - destruct a as [| s a1].
    + cbn [app] in Eu. destruct (Reste_cons b Hb) as [[b' Eb] | [m [q [Hq Eb]]]]; subst b; [discriminate Eu |].
      destruct m as [| m']; cbn [lpow app] in Eu.
      * destruct (Queue_cons q Hq) as [q' Eq]. subst q. discriminate Eu.
      * zero_un_contradiction Eu.
    + cbn [app] in Eu. injection Eu as Es Eu1. subst s.
      destruct (Image_cons0 _ Ha) as [Ha1 | [m [v [Ev _]]]]; [| subst a1; zero_un_contradiction Eu1].
      destruct a1 as [| s a2].
      * cbn [app] in Eu1. destruct (Reste_cons b Hb) as [[b' Eb] | [m [q [Hq Eb]]]]; subst b; [discriminate Eu1 |].
        destruct m as [| m']; cbn [lpow app] in Eu1.
        -- destruct (Queue_cons q Hq) as [q' Eq]. subst q. discriminate Eu1.
        -- zero_un_contradiction Eu1.
      * cbn [app] in Eu1. injection Eu1 as Es Eu2. subst s.
        destruct (Image_cons0 _ Ha1) as [Ha2 | [m [v [Ev _]]]]; [| subst a2; zero_un_contradiction Eu2].
        destruct a2 as [| s a3].
        -- (* a = 0 0 : b = 0 0 q, w = q w' *)
           cbn [app] in Eu2. destruct (Reste_cons b Hb) as [[b' Eb] | [m [q [Hq Eb]]]]; subst b; [discriminate Eu2 |].
           destruct m as [| m']; cbn [lpow app] in Eu2.
           ++ injection Eu2 as Ew. subst w.
              destruct (CtxW_0_queue q w' Hq Hw') as [H | Eq].
              ** left. exists (q ++ w'). split; [exact H | exact E].
              ** right. subst q. exists w'. split; [exact Hw' | rewrite E; reflexivity].
           ++ zero_un_contradiction Eu2.
        -- cbn [app] in Eu2. injection Eu2 as Es Eu3. subst s.
           destruct (Image_cons0 _ Ha2) as [Ha3 | [m [v [Ev _]]]]; [| subst a3; zero_un_contradiction Eu3].
           destruct a3 as [| s a4].
           ++ (* a = 0 0 0 : b w' = 0 w *)
              cbn [app] in Eu3. left. exists w. split; [| exact E].
              cbn [lpow app]. first [rewrite Eu3 | rewrite <- Eu3]. exact (C_suite [] b w' Im_vide Hb Hw').
           ++ (* a = 0 0 0 0 a4 *)
              cbn [app] in Eu3. injection Eu3 as Es Eu4. subst s.
              left. exists w. split; [| exact E].
              cbn [lpow app]. first [rewrite Eu4 | rewrite <- Eu4]. exact (C_suite (0 :: a4) b w' Ha3 Hb Hw').
Qed.

(* ---------- 4. Relecture de la queue quand elle touche la queue morte 11 ---------- *)

Lemma retour_g_11 W c L j c' j' w' : c + 3 * j + 2 = c' + 3 * j' ->
  retour_g W c L j 0 ([1;1] *> w' *> const 0) = retour_g W c' L j' 0 (w' *> const 0).
Proof.
  intros H. unfold retour_g, qz. rewrite <- H, (lpow_add _ (c + 3 * j) 2), Str_app_assoc. reflexivity.
Qed.

Lemma progress_eq_r c K K' : c -->+ K -> K = K' -> c -->+ K'.
Proof. intros H E. subst K'. exact H. Qed.

(* Le coin : queue 11 (c = 2, j = 0) collee a la queue morte 11, aucun zero entre elles. *)
Definition Coin (c : Q * tape) : Prop :=
  exists W L w', c = retour_g W 2 L O 0 ([1;1] *> w' *> const 0) /\ Gauche W /\ PS L /\ CtxW w'.

(* Liste  P ++ [x + 2; 0]  (regle A avec j = 0) : le bloc x + 2 se relit comme la queue c = 6 T_x, a deux zeros de
   l'obstacle 1111 w'. *)
Lemma retour_g_coin W P x w' :
  retour_g W 2 (P ++ [S (S x); O]) O 0 ([1;1] *> w' *> const 0) = retour_g W 6 P x 2 ([1;1;1;1] *> w' *> const 0).
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons, blocks_cons.
  replace (3 * S (S x)) with (6 + 3 * x) by lia. reflexivity.
Qed.

Lemma coin_x2 W P x w' : Gauche W -> nz P -> CtxW w' ->
  Collision (retour_g W 2 (P ++ [S (S x); O]) O 0 ([1;1] *> w' *> const 0)).
Proof.
  intros HG HP Hw'. rewrite retour_g_coin. unfold Collision.
  exists W. exists O. exists 6. exists P. exists x. exists 2. exists ([1;1;1;1] *> w' *> const 0). split; [reflexivity |].
  repeat split; [lia | exact HG | left; reflexivity | left; apply PS_nz; exact HP |].
  exists ([1;1;1;1] ++ w'). split.
  - exact (C_suite [0;0;0] [1;1;1;1] w' (Image_zeros 3) R_j4 Hw').
  - rewrite Str_app_assoc. reflexivity.
Qed.

(* ---------- 5. La liste : un passage mene a un retour PM ou a un debut de plongee sur W ---------- *)

Definition SortiePassage (W : side) (c n : nat) (R : side) (K : Q * tape) : Prop :=
  (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
  \/ (exists r, K = W <{{A}} r /\ DebutPlongee c n R r).

Lemma passage_sortie W k c (Hc : offset c) L j n R : PS0 L -> 4 <= n ->
  exists K, retour_k W (S k) c L j n R -->+ K /\ SortiePassage W c n R K.
Proof.
  intros HL Hn. destruct k as [| k0].
  - destruct HL as [HPS | [Z1 [HZ1 EZ]]].
    + destruct (fermeture_pm_kp W c Hc L j n R HPS Hn) as [K [HK Hs]].
      destruct (sortie_kp_W W c Hc n R K Hs) as [K' [HK' [Hres | Hres]]].
      * exists K'. split; [eapply progress_evstep_trans; [exact HK | exact HK'] | left; exact Hres].
      * destruct (plongee_W_debut W c n R K' Hres) as [r [E Hd]].
        exists K'. split; [eapply progress_evstep_trans; [exact HK | exact HK'] | right; exists r; auto].
    + subst L. destruct (debut_bloc_vide W c Hc Z1 j n R (PS_headok Z1 HZ1)) as [r [Hr Hd]].
      exists (W <{{A}} r). split; [exact Hr | right; exists r; auto].
  - destruct (fermeture_kp W k0 c Hc L j n R HL Hn) as [K [HK Hs]].
    destruct (sortie_kp_W W c Hc n R K Hs) as [K' [HK' [Hres | Hres]]].
    + exists K'. split; [eapply progress_evstep_trans; [exact HK | exact HK'] | left; exact Hres].
    + destruct (plongee_W_debut W c n R K' Hres) as [r [E Hd]].
      exists K'. split; [eapply progress_evstep_trans; [exact HK | exact HK'] | right; exists r; auto].
Qed.

(* Un debut de plongee sur un mur Gauche, avec le contexte du compteur : Assemblage.Plongee. *)
Lemma debut_Plongee W c n R r : Gauche W -> offset c -> Ctx n R -> DebutPlongee c n R r ->
  Assemblage.Plongee (W <{{A}} r).
Proof.
  intros HG Hc HC Hd. exists W, r, c, n, R.
  split; [reflexivity | split; [exact HG | split; [exact Hc | split; [apply DebutPlongee_complet, Hd | exact HC]]]].
Qed.

(* ---------- 6. Le theoreme : la fleche du passage ---------- *)

(* Sans hypothese : depuis un compteur de l'invariant, la machine atteint Inv, Collision, Plongee ou le coin. *)
Theorem passage_P_coin : forall c, InvCompteur c ->
  exists c', c -->+ c' /\ (Inv c' \/ Collision c' \/ Assemblage.Plongee c' \/ Coin c').
Proof.
  intros c [W [k [cc [L [j [n [R [Ec [HG [Hc [HL [Hn HC]]]]]]]]]]]]. subst c.
  destruct (passage_sortie W k cc Hc L j n R HL Hn) as [K [HK Hs]].
  destruct Hs as [[W' [Ls' [j' [k' [HW [Hk [EK HL']]]]]]] | [r [EK Hd]]].
  - subst K. pose proof (Gauche_MurK W W' HW HG) as HG'.
    remember (n - k') as m eqn:Em. destruct (le_lt_dec 4 m) as [H4 | H4].
    + (* au moins 4 zeros : Inv *)
      exists (retour_g W' cc Ls' j' m R). split; [exact HK |]. left. left.
      exists W'. exists O. exists cc. exists Ls'. exists j'. exists m. exists R. split; [reflexivity |].
      repeat split; [exact HG' | exact Hc | left; exact HL' | exact H4 |].
      apply (Ctx_moins_k k'); [lia |]. replace (m + k') with n by lia. exact HC.
    + destruct m as [| g].
      * (* aucun zero : n = 4, k' = 4 *)
        assert (HC4 : Ctx 4 R) by (replace 4 with n by lia; exact HC).
        destruct (Ctx_4_1 R HC4) as [HC1 | [w' [Hw' ER]]].
        -- exists (retour_g W' cc Ls' j' 0 R). split; [exact HK |]. right. left.
           exists W'. exists O. exists cc. exists Ls'. exists j'. exists O. exists R. split; [reflexivity |].
           repeat split; [lia | exact HG' | exact Hc | left; exact HL' | exact HC1].
        -- subst R. destruct Hc as [E6 | [E7 | E2]].
           ++ subst cc. exists (retour_g W' 2 Ls' (j' + 2) 0 (w' *> const 0)). split.
              { exact (progress_eq_r _ _ _ HK (retour_g_11 W' 6 Ls' j' 2 (j' + 2) w' ltac:(lia))). }
              right. left. exists W'. exists O. exists 2. exists Ls'. exists (j' + 2). exists O. exists (w' *> const 0). split; [reflexivity |].
              repeat split; [lia | exact HG' | right; right; reflexivity | left; exact HL' |].
              exists w'. split; [cbn [lpow app]; apply CtxW_plus; exact Hw' | reflexivity].
           ++ subst cc. exists (retour_g W' 6 Ls' (j' + 1) 0 (w' *> const 0)). split.
              { exact (progress_eq_r _ _ _ HK (retour_g_11 W' 7 Ls' j' 6 (j' + 1) w' ltac:(lia))). }
              right. left. exists W'. exists O. exists 6. exists Ls'. exists (j' + 1). exists O. exists (w' *> const 0). split; [reflexivity |].
              repeat split; [lia | exact HG' | left; reflexivity | left; exact HL' |].
              exists w'. split; [cbn [lpow app]; apply CtxW_plus; exact Hw' | reflexivity].
           ++ subst cc. destruct j' as [| j''].
              ** (* le coin *)
                 exists (retour_g W' 2 Ls' O 0 ([1;1] *> w' *> const 0)). split; [exact HK |].
                 right. right. right. exists W'. exists Ls'. exists w'. auto.
              ** exists (retour_g W' 7 Ls' j'' 0 (w' *> const 0)). split.
                 { exact (progress_eq_r _ _ _ HK (retour_g_11 W' 2 Ls' (S j'') 7 j'' w' ltac:(lia))). }
                 right. left. exists W'. exists O. exists 7. exists Ls'. exists j''. exists O. exists (w' *> const 0). split; [reflexivity |].
                 repeat split; [lia | exact HG' | right; left; reflexivity | left; exact HL' |].
                 exists w'. split; [cbn [lpow app]; apply CtxW_plus; exact Hw' | reflexivity].
      * (* 1 a 3 zeros : Collision *)
        exists (retour_g W' cc Ls' j' (S g) R). split; [exact HK |]. right. left.
        exists W'. exists O. exists cc. exists Ls'. exists j'. exists (S g). exists R. split; [reflexivity |].
        repeat split; [lia | exact HG' | exact Hc | left; exact HL' |].
        apply (Ctx_moins_k (n - S (S g))); [lia |]. replace (S (S g) + (n - S (S g))) with n by lia. exact HC.
  - (* debut de plongee sur W *)
    subst K. exists (W <{{A}} r). split; [exact HK |]. right. right. left.
    exact (debut_Plongee W cc n R r HG Hc HC Hd).
Qed.

(* Le coin pour les listes de la regle A (bloc x + 2 puis bloc vide) est deja une Collision. *)
Corollary coin_x2_P W P x w' : Gauche W -> nz P -> CtxW w' ->
  Assemblage.P (retour_g W 2 (P ++ [S (S x); O]) O 0 ([1;1] *> w' *> const 0)).
Proof. intros HG HP Hw'. right. left. exact (coin_x2 W P x w' HG HP Hw'). Qed.

Section Passage.

(* Le coin mene (en zero pas ou plus) a un etat de la recurrence. Non prouve ; voir l'avertissement en tete :
   avec le Ctx actuel cette hypothese est suspecte, comme toute fermeture de P. *)
Hypothesis H_coin : forall c, Coin c -> exists c', c -->* c' /\ Assemblage.P c'.

(* L'enonce exact de Assemblage.H_F18_passage. *)
Theorem passage_P : forall c, InvCompteur c ->
  exists c', c -->+ c' /\ (Inv c' \/ Collision c' \/ Assemblage.Plongee c').
Proof.
  intros c Hc. destruct (passage_P_coin c Hc) as [c' [Hrun [HI | [HCo | [HP | HCoin]]]]].
  - exists c'. auto.
  - exists c'. auto.
  - exists c'. auto.
  - destruct (H_coin c' HCoin) as [c'' [Hrun' HP]].
    exists c''. split; [eapply progress_evstep_trans; [exact Hrun | exact Hrun'] | exact HP].
Qed.

End Passage.
