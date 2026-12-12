(* Machine 2 : « Phi avec obstacle » (carte F12 et F13, SQUELETTE ligne « Phi avec obstacle »), 12 decembre 2026,
   seance Fable 6.

   Entree : le front de plongee arrive au ruban vide a gauche :
       const 0 <{{A}} 1 0^N R        (tete en A sur le premier 0 vide, le 1 du front, N zeros, puis le reste R).
   Phi.phi et Phi.phi1 supposent au moins 220 (ou 156) zeros. Sur la vraie trajectoire (bb6/invariant/resultats/
   phi-resume.md, 165 entrees aux passages 2 a 6), 145 entrees ont moins de zeros : N = 8 (82 fois), 26, 27, 32, 35, 38
   (62 fois), 156 (une fois), puis une liste figee ou des debris. Il suffit (decision d'Esdras) que chaque entree mene
   a un etat de la recurrence d'Assemblage (Inv, Collision ou Plongee) : tourner sans fin dans les mini-niveaux est
   permis.

   Banc (bb6/invariant/phi/lecture_obstacle.py, vraie machine, sentinelle apres le prefixe) : entre l'entree et le
   PREMIER retour au mur, la machine ne lit que

   1. 12 zeros apres le 1 du front, quel que soit le reste (184 pas) :
          const 0 <{{A}} 1 0^12 0^n R  -->+  1^3 A> 0 1111 0 1^6 0 0 11 0^n R
      c'est-a-dire  retour_g (const 0 <* 111) 2 [2; 0] 0 n R  (mur de 3 uns, liste [2; 0], T0, c = 2). Cela couvre les
      63 entrees reelles a N >= 26 (l'obstacle n'est pas touche : n = N - 12 >= 14 zeros devant lui) et, en general,
      toute entree a N >= 16 zeros (Inv) ou 12 <= N <= 15 (Collision, moins de 4 zeros devant l'obstacle).
   2. N = 8 : la liste figee  1^7 0 111 0 11  (compteur mort [0; 1; 1] T0 c = 2, marque fondue 1^7) puis 4 zeros
      (268 pas) :
          const 0 <{{A}} 1 0^8 1^7 0 111 0 11 0^4 0^n R  -->+  1^3 A> 0 1111 0 1^6 0 1^9 0 111 0 0 11 0^n R
      c'est-a-dire  retour_g (const 0 <* 111) 2 [2; 3; 1; 0] 0 n R : la liste figee est absorbee dans la liste du
      nouveau compteur (1^7 devient le bloc 3, le bloc 1 est garde, la queue 11 est repoussee derriere un bloc vide).
      Ce sont les 82 entrees reelles a 8 zeros (toutes avec cette liste figee).

   Les deux calculs sont prouves par calcul fixe (Phi.calcul_fixe : TM.multistep_c evalue par vm_compute) pour un reste
   R quelconque au-dela du prefixe lu. Puis : chaque retour atteint est dans Assemblage.Inv (mur Gauche, liste PS,
   decalage 2, au moins 4 zeros, contexte Ctx), et le contexte du retour se deduit de celui de l'entree par deux
   lemmes sur Ctx : un reste de la grammaire devant des zeros se rajoute (Ctx_reste), et retirer des zeros en garde au
   moins 2 (Ctx_moins_k : la grammaire CONTEXTE3B accepte  0 0 q  mais pas  0 q  pour une queue q = 11).

   Non couvert (jamais vu au banc) : N de 9 a 11 avec un obstacle, N <= 7, et les obstacles autres que des zeros a
   moins de 12 cases du front (le calcul depend alors de l'obstacle : seule la forme N = 8 reelle est traitee). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles PM DefsK FermetureK PlongeeK Phi Assemblage.

(* Le mur de 3 uns pose sur le ruban vide : une piece 111. *)
Definition W3 : side := const 0 <* [1;1;1].

Lemma Gauche_W3 : Gauche W3.
Proof. exact (G_piece _ P111 G_vide). Qed.

(* ---------- 1. Les deux calculs fixes ---------- *)

(* 184 pas, 12 zeros lus apres le 1 du front, aucune lecture au-dela. *)
Theorem phi_vide_12 n R :
  const 0 <{{A}} [1] *> [0]^^12 *> [0]^^n *> R -->+ retour_g W3 2 [2; O] O n R.
Proof. unfold retour_g, qz, W3. calcul_fixe 183. Qed.

(* La liste figee de l'entree a 8 zeros : marque fondue 1^7, bloc 1, queue 11 (compteur mort [0; 1; 1] T0 c = 2). *)
Definition figee8 : list Sym := [1]^^7 ++ [0] ++ [1;1;1] ++ [0] ++ [1;1].

(* 268 pas : 8 zeros, la liste figee, puis 4 zeros lus, aucune lecture au-dela. *)
Theorem phi_obstacle_8 n R :
  const 0 <{{A}} [1] *> [0]^^8 *> figee8 *> [0]^^4 *> [0]^^n *> R -->+ retour_g W3 2 [2; 3; 1%nat; O] O n R.
Proof. unfold retour_g, qz, W3, figee8. calcul_fixe 267. Qed.

(* ---------- 2. Les listes atteintes sont dans PS ---------- *)

Lemma PS_20 : PS [2; O].
Proof.
  apply (PS_intro [2] [O]); [apply nz_single; lia | apply PR_sub, PS_nil | intros _; discriminate].
Qed.

Lemma PS_2310 : PS [2; 3; 1%nat; O].
Proof.
  apply (PS_intro [2; 3; 1%nat] [O]).
  - repeat (apply nz_cons; split; [lia |]). constructor.
  - apply PR_sub, PS_nil.
  - intros _; discriminate.
Qed.

(* ---------- 3. Le contexte droit : deux lemmes sur Ctx ---------- *)

Lemma Image_zeros n : Image ([0]^^n).
Proof. induction n as [| n IH]; [exact Im_vide | exact (Im_zero _ IH)]. Qed.

(* Un reste de la grammaire, puis m zeros, puis un contexte R de m : un contexte, quel que soit le nombre n de zeros
   devant le reste. *)
Lemma Ctx_reste n b m R : Reste b -> Ctx m R -> Ctx n (b *> [0]^^m *> R).
Proof.
  intros Hb [w [Hw E]]. exists (b ++ [0]^^m ++ w). split.
  - exact (C_suite ([0]^^n) b ([0]^^m ++ w) (Image_zeros n) Hb Hw).
  - rewrite E. repeat rewrite Str_app_assoc. reflexivity.
Qed.

(* Les mots de la grammaire qui commencent par 1. *)
Lemma Queue_cons q : Queue q -> exists q', q = 1 :: q'.
Proof.
  intros [j | j | j].
  - exists ([1]^^(5 + 3 * j)). reflexivity.
  - exists ([1]^^(6 + 3 * j)). reflexivity.
  - exists ([1]^^(1 + 3 * j)). reflexivity.
Qed.

Lemma lpow1_3S m x : [1]^^(3 * S m) ++ x = 1 :: ([1]^^(2 + 3 * m) ++ x).
Proof. replace (3 * S m) with (S (2 + 3 * m)) by lia. reflexivity. Qed.

Lemma Reste_cons b : Reste b ->
  (exists b', b = 1 :: b') \/ (exists m q, Queue q /\ b = 0 :: [1]^^(3 * m) ++ 0 :: q).
Proof.
  intros [m L q Hq | m q Hq | | | m].
  - left. exists ([1]^^(3 + 3 * S m) ++ blocks L ++ [0] ++ q). reflexivity.
  - right. exists m, q. split; [exact Hq | reflexivity].
  - left. eexists. reflexivity.
  - left. eexists. reflexivity.
  - left. exists ([1]^^(4 + m)). reflexivity.
Qed.

(* Retirer un zero devant un mot de la grammaire, quand il en reste au moins deux. *)
Lemma CtxW_moins v : CtxW (0 :: 0 :: 0 :: v) -> CtxW (0 :: 0 :: v).
Proof.
  intros H. inversion H as [w Hw E | a b w Ha Hb Hw E]; clear H.
  - subst w. inversion Hw as [| w' Hw' E' | m w' Hw' E']; clear Hw; subst;
      first [apply C_fin; exact Hw' | cbn [app] in E'; first [discriminate | rewrite lpow1_3S in E'; discriminate]].
  - destruct a as [| s a'].
    + cbn in E. destruct (Reste_cons b Hb) as [[b' Eb] | [m [q [Hq Eb]]]]; subst b.
      * discriminate.
      * destruct m as [| m].
        -- cbn in E. destruct (Queue_cons q Hq) as [q' Eq]. subst q. discriminate.
        -- cbn [app] in E. first [discriminate | rewrite lpow1_3S in E; discriminate].
    + inversion Ha as [| a'' Ha'' Ea | m a'' Ha'' Ea]; clear Ha; subst; cbn [app] in E;
        first [discriminate | rewrite lpow1_3S in E; discriminate
              | injection E as E; rewrite <- E; eapply C_suite; eassumption].
Qed.

Lemma Ctx_moins n R : 2 <= n -> Ctx (S n) R -> Ctx n R.
Proof.
  intros Hn [w [Hw E]]. exists w. split; [| exact E].
  destruct n as [| [| n]]; [lia | lia |].
  cbn [lpow app] in Hw |- *. apply CtxW_moins. exact Hw.
Qed.

(* Retirer k zeros en gardant au moins 2 : le cas des zeros lus par un calcul fixe ou consommes par un passage. *)
Lemma Ctx_moins_k k n R : 2 <= n -> Ctx (n + k) R -> Ctx n R.
Proof.
  induction k as [| k IH]; intros Hn H.
  - rewrite Nat.add_0_r in H. exact H.
  - apply IH; [exact Hn |]. apply Ctx_moins; [lia |]. replace (S (n + k)) with (n + S k) by lia. exact H.
Qed.

(* ---------- 4. Les retours atteints sont dans l'invariant ---------- *)

(* Un retour de marque 1, decalage 2, liste PS, sur le mur de 3 uns, avec au moins 4 zeros et un contexte. *)
Lemma inv_W3 L n R : PS L -> 4 <= n -> Ctx n R -> Inv (retour_g W3 2 L O n R).
Proof.
  intros HL Hn HC. left. unfold InvCompteur.
  exists W3. exists O. exists 2. exists L. exists O. exists n. exists R. split; [reflexivity |].
  repeat split; [exact Gauche_W3 | right; right; reflexivity | left; exact HL | exact Hn | exact HC].
Qed.

(* Moins de 4 zeros devant l'obstacle : collision en cours. *)
Lemma collision_W3 L g R : PS L -> g <= 3 -> Ctx (S g) R -> Collision (retour_g W3 2 L O g R).
Proof.
  intros HL Hg HC. unfold Collision.
  exists W3. exists O. exists 2. exists L. exists O. exists g. exists R. split; [reflexivity |].
  repeat split; [exact Hg | exact Gauche_W3 | right; right; reflexivity | left; exact HL | exact HC].
Qed.

(* Entree sur le ruban vide avec N >= 16 zeros puis un reste R dont le contexte est celui des N - 12 zeros restants :
   le premier retour est dans l'invariant (63 entrees reelles sur 165 : N = 26, 27, 32, 35, 38, 156). *)
Theorem entree_vide_inv N R : 16 <= N -> Ctx (N - 12) R ->
  exists c', const 0 <{{A}} [1] *> [0]^^N *> R -->+ c' /\ Inv c'.
Proof.
  intros HN HC. exists (retour_g W3 2 [2; O] O (N - 12) R). split.
  - replace N with (12 + (N - 12)) at 1 by lia. rewrite lpow_add, Str_app_assoc. apply phi_vide_12.
  - apply inv_W3; [exact PS_20 | lia | exact HC].
Qed.

(* Meme entree avec le contexte donne a l'entree (Ctx N R, au moins 14 zeros devant l'obstacle). *)
Corollary entree_vide_inv_ctx N R : 16 <= N -> Ctx N R ->
  exists c', const 0 <{{A}} [1] *> [0]^^N *> R -->+ c' /\ Inv c'.
Proof.
  intros HN HC. apply entree_vide_inv; [exact HN |].
  apply (Ctx_moins_k 12); [lia |]. replace (N - 12 + 12) with N by lia. exact HC.
Qed.

(* 12 a 15 zeros : le premier retour a moins de 4 zeros devant le reste, c'est une collision en cours. *)
Theorem entree_vide_collision N R : 12 <= N -> N <= 15 -> Ctx (N - 11) R ->
  exists c', const 0 <{{A}} [1] *> [0]^^N *> R -->+ c' /\ Collision c'.
Proof.
  intros HN1 HN2 HC. exists (retour_g W3 2 [2; O] O (N - 12) R). split.
  - replace N with (12 + (N - 12)) at 1 by lia. rewrite lpow_add, Str_app_assoc. apply phi_vide_12.
  - apply collision_W3; [exact PS_20 | lia |]. replace (S (N - 12)) with (N - 11) by lia. exact HC.
Qed.

(* Toute entree a N >= 13 zeros avec un contexte mene a un etat de la recurrence (N = 12 : le retour n'a aucun zero
   devant le reste et Collision demande Ctx 1 R, qui ne se deduit pas de Ctx 12 R : voir entree_vide_collision). *)
Corollary entree_vide_P N R : 13 <= N -> Ctx N R ->
  exists c', const 0 <{{A}} [1] *> [0]^^N *> R -->+ c' /\ P c'.
Proof.
  intros HN HC. destruct (le_lt_dec 16 N) as [H16 | H16].
  - destruct (entree_vide_inv_ctx N R H16 HC) as [c' [Hc HI]]. exists c'. split; [exact Hc | left; exact HI].
  - assert (HN1 : 12 <= N) by lia. assert (HN2 : N <= 15) by lia.
    assert (HC' : Ctx (N - 11) R) by (apply (Ctx_moins_k 11); [lia |]; replace (N - 11 + 11) with N by lia; exact HC).
    destruct (entree_vide_collision N R HN1 HN2 HC') as [c' [Hc HI]].
    exists c'. split; [exact Hc | right; left; exact HI].
Qed.

(* L'entree reelle a 8 zeros : la liste figee est absorbee, le retour [2; 3; 1; 0] T0 c = 2 est dans l'invariant des que
   le contexte apres les 4 zeros lus a au moins 4 zeros (82 entrees reelles sur 165). *)
Theorem entree_8_inv n R : 4 <= n -> Ctx n R ->
  exists c', const 0 <{{A}} [1] *> [0]^^8 *> figee8 *> [0]^^4 *> [0]^^n *> R -->+ c' /\ Inv c'.
Proof.
  intros Hn HC. exists (retour_g W3 2 [2; 3; 1%nat; O] O n R). split.
  - apply phi_obstacle_8.
  - apply inv_W3; [exact PS_2310 | exact Hn | exact HC].
Qed.

(* La liste figee est un reste de la grammaire (R_figee : marque fondue 1^(4 + 3), blocs [1], queue 11). *)
Lemma figee8_reste : Reste figee8.
Proof. exact (R_figee 0 [1%nat] ([1]^^(2 + 3 * 0)) (Q2 0)). Qed.

(* Le contexte de l'entree a 8 zeros, tel que la plongee le laisse (8 zeros, la liste figee, m zeros, R) : c'est un
   contexte des que celui de R l'est. Reciproquement l'enonce entree_8_inv ne demande que Ctx n R avec m = 4 + n. *)
Lemma ctx_entree_8 m R : Ctx m R -> Ctx 8 (figee8 *> [0]^^m *> R).
Proof. intros HC. apply Ctx_reste; [exact figee8_reste | exact HC]. Qed.

(* Variante de entree_8_inv avec le contexte de la plongee : m >= 8 zeros apres la liste figee, Ctx m R. *)
Corollary entree_8_inv_ctx m R : 8 <= m -> Ctx m R ->
  exists c', const 0 <{{A}} [1] *> [0]^^8 *> figee8 *> [0]^^m *> R -->+ c' /\ Inv c'.
Proof.
  intros Hm HC.
  assert (E : [0]^^m = [0]^^4 ++ [0]^^(m - 4)) by (rewrite <- lpow_add; f_equal; lia).
  rewrite E, Str_app_assoc. apply entree_8_inv; [lia |]. apply (Ctx_moins_k 4); [lia |]. replace (m - 4 + 4) with m by lia. exact HC.
Qed.

(* L'entree reelle a 8 zeros vue depuis le haut du mur : deux pieces 111 sur le ruban vide, le front  1 0 0  devant la
   liste figee (DebutPlongee avec ps = [], r0 = liste figee du compteur mort [0; 1; 1] T0 c = 2 : FondReel.reste_vide
   avec Y = [1; 1]). Les deux pieces sont traversees (PlongeeK.traversee_piece : debris 0 0 0 chacune), la machine
   arrive sur le ruban vide avec 2 + 6 = 8 zeros, puis entree_8_inv. *)
Theorem plongee_111_111_8_inv n R : 4 <= n -> Ctx n R ->
  exists c', const 0 <* [1;1;1] <* [1;1;1] <{{A}} [1;0;0] *> figee8 *> [0]^^4 *> [0]^^n *> R -->+ c' /\ Inv c'.
Proof.
  intros Hn HC. destruct (entree_8_inv n R Hn HC) as [c' [Hc HI]]. exists c'. split; [| exact HI].
  eapply evstep_progress_trans; [| exact Hc].
  fol (traversee_piece P111 (const 0 <* [1;1;1])). cbn [pose debris_piece].
  fol (traversee_piece P111 (const 0)). cbn [pose debris_piece]. fin.
Qed.

(* ---------- 5. Les restes reels des autres familles sont dans la grammaire ---------- *)

(* N = 26, 32, 35, 38 : listes figees  1^7 0 1^6 0 q  avec q = 1^6, 1^11 ou 1^12. *)
Lemma reste_726_q j c : (c = 6 \/ c = 7 \/ c = 2) ->
  Reste ([1]^^7 ++ [0] ++ [1]^^6 ++ [0] ++ [1]^^(c + 3 * j)).
Proof.
  intros Hc.
  assert (HQ : Queue ([1]^^(c + 3 * j))) by (destruct Hc as [E | [E | E]]; subst; constructor).
  exact (R_figee 0 [2] _ HQ).
Qed.

(* N = 27 et N = 156 : debris 1^6 (reste de jonction 1^(5 + 1)). *)
Lemma reste_16 : Reste ([1]^^6).
Proof. exact (R_j5 1). Qed.
