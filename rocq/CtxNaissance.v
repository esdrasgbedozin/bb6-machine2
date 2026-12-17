(* Machine 2 : le contexte droit NE de l'histoire (seance Fable 13, 16 decembre 2026, Claude Fable 5.1).

   Consigne d'Esdras (15 decembre) : ecrire le contexte droit comme une pile d'objets nes par les lemmes prouves, jamais
   modifies, seulement consommes ; et definir la famille des listes qui peuvent mourir PAR INDUCTION, avec tous les
   mecanismes connus (collisions comprises), au lieu de la calculer.

   Trois etages :
   1. [Atteint k c L j] (avec [Remontee Ls]) : les compteurs atteignables au retour au mur, marque 1^(3k+1), decalage c,
      liste L, queue Tj. Chaque constructeur est un mecanisme connu :
        - departs : premier domino (Assemblage.premier_retour), Phi (Phi.phi1, Phi.phi), Phi avec obstacle
          (PhiObstacle.phi_vide_12, phi_obstacle_8) ;
        - regles de niveau : passage [pas] (DefsK.passage_k), E1 (Regles.E1_g, marque 1^10), fusion « 1 0 x »
          (DefsK.fusion_10_k_g), pont a marque k >= 2 (DefsK.pont_k_bloc, pont_k_00) ;
        - jonction d'un compteur de remontee (Jonction.jonction, relation [vide]) ;
        - collision avec un reliquat 1^(3m) a decalage 6 (Collision6, relecture litterale ; m quelconque : debris
          d'une piece mur_k m ; pour m = 1 la lecture rend un compteur de remontee) ;
        - collision avec un vestige de F8 (VestigeF8.vestige_relecture, vestige_n4 a n7) ;
        - naissance de c = 2 par un compteur c = 7 sur le vestige c = 6 (carte F10, BANC SEULEMENT) ;
        - reveil d'une liste figee (ReveilGeneral.reveil_general, ReveilIrregulier.reveil_k_m) : la liste figee
          repart avec son propre decalage et sa propre queue.
      [Remontee Ls] : les listes rendues par un fond (queue vide) : Phi (FondReel3.fond_relique), couches de reveil
      (ReveilGeneral.fond_reveil_6, fond_reveil_7_1, fond_reveil_7_3, fond_jonction_reveil_2_2 ; loi D_m de
      ReveilIrregulier pour la marque fondue 1^(3(mm+1)+1), lue dans mur_reveil_m), reliquat 1^3 lu comme un chiffre.
   2. [ResteN b] : les restes nes d'un niveau mort : liste figee (FondReel.reste_vide : marque fondue 1^(3 y1 + 4),
      blocs de la suite, queue 1^(c+3j) ; sans queue pour un compteur de remontee ; 1^(4+c+3j) pour la liste [0]),
      vestige de F8 avec son zero de tete (0 1^(3a) 0 1^c'), sortie de jonction de la liste [1] (1^7).
   3. [CtxNW w] : la pile des strates  0^a  debris ps  reste  (PlongeeK.debris : image exacte d'un mur MurK mange),
      et [CtxN n R] comme Assemblage.Ctx.
   Theoreme : CtxN n R -> Assemblage.Ctx n R  (CtxN_Ctx) : tout ce qui est prouve sur Ctx (Passage.v, PhiObstacle.v)
   s'applique au contexte ne de l'histoire.

   Ce qui est marque BANC ou SUPPOSE dans les constructeurs n'est pas prouve par un lemme de machine : voir le rapport
   de la seance (bb6/invariant/seance21/). Aucune definition validee n'est modifiee ; Assemblage.v n'est pas touche.
   Miroir Python : bb6/invariant/seance21/naissance.py. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles PM DefsK PlongeeK Jonction ReveilGeneral VestigeF8 Assemblage PhiObstacle.

(* ---------- 0. La liste rendue par le fond d'une couche de reveil (c, g), marque fondue 1^(3 (mm + 1) + 1) ----------
   Lue dans ReveilIrregulier.mur_reveil_m (lemmes mur_reveil_m_6_1, _6_3, _7_1, _7_3 ; (6, 0) et (6, 2) par la meme
   lecture rstack). mm = 1 redonne ReveilGeneral.liste_reveil_6. Pour c = 7 le premier fond rend [mm] et laisse la
   liste  L ++ [j + 2]  (g = 1) ou  L ++ [j; 1; 1]  (g = 3) dont le dernier chiffre a cede son zero : rendue plus tard
   (Rm_couche_7_1, Rm_couche_7_3). Pour (2, 2) la couche est le fond reel a reliquat de FondReel3 (mm = 1 seulement :
   fond_relique lit le reliquat comme 0 0 0 1). Pour (2, 3) : SUPPOSE (reliquat 1^7 0, aucun lemme de fond). *)
Definition liste_reveil_m (mm : nat) (L : list nat) (j c g : nat) : list nat :=
  match c, g with
  | 6%nat, 0%nat => L ++ [j + 2 + mm]
  | 6%nat, 1%nat => L ++ [j + 2; mm]
  | 6%nat, 2%nat => L ++ [j; 1%nat; S mm]
  | 6%nat, 3%nat => L ++ [j; 1%nat; 1%nat; mm]
  | 7%nat, 1%nat => [mm]
  | 7%nat, 3%nat => [mm]
  | 2%nat, 2%nat => L ++ [j; O; O; O; 1%nat]
  | 2%nat, 3%nat => L ++ [j]
  | _, _ => L
  end.

Lemma liste_reveil_m_6 L j g : g <= 3 -> liste_reveil_m 1 L j 6 g = liste_reveil_6 L j g.
Proof.
  intros Hg. destruct g as [| [| [| [| g]]]]; [| | | | lia]; unfold liste_reveil_m, liste_reveil_6.
  - f_equal. f_equal. lia.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* ---------- 1. Les compteurs atteignables et les listes de remontee ---------- *)
Inductive Atteint : nat -> nat -> list nat -> nat -> Prop :=
(* departs : calcul fixe depuis le ruban vide *)
| At_domino : Atteint 1 6 [3; O] O                                          (* Assemblage.premier_retour *)
| At_phi1 : Atteint 1 2 [1%nat; 4; O] O                                     (* Phi.phi1 *)
| At_phi : Atteint 1 7 [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2] 6          (* Phi.phi *)
| At_phi12 : Atteint 1 2 [2; O] O                                           (* PhiObstacle.phi_vide_12 *)
| At_phi8 : Atteint 1 2 [2; 3; 1%nat; O] O                                  (* PhiObstacle.phi_obstacle_8 *)
(* regles de niveau *)
| At_pas k c L j L' j' : Atteint (S k) c L j -> pas L j L' j' -> Atteint 1 c L' j'            (* DefsK.passage_k *)
| At_E1 c Z j : Atteint 1 c (1%nat :: O :: 1%nat :: Z) j -> headok Z -> Atteint 3 c Z j        (* Regles.E1_g *)
| At_fusion10 k c x X' j : Atteint (S k) c (1%nat :: O :: x :: X') j -> Atteint (x + 2) c X' j (* DefsK.fusion_10_k_g *)
| At_pont_bloc m c y Y' j : Atteint (S (S m)) c (O :: S y :: Y') j -> Atteint (y + 2) c Y' j   (* DefsK.pont_k_bloc *)
| At_pont_00 m c Y' j : Atteint (S (S m)) c (O :: O :: Y') j -> Atteint 1 c Y' j               (* DefsK.pont_k_00 *)
(* jonction (F5) : un compteur de remontee recoit une queue *)
| At_jonction Ls Ls' j' : Remontee Ls -> vide Ls Ls' j' -> Atteint 1 6 Ls' j'                (* Jonction.jonction *)
(* collision avec un reliquat 1^(3 m') (debris d'une piece mur_k m'), decalage 6, trou g <= 3 (F7) : relecture
   litterale, Collision6.collision_g0 a g3 pour m' = 2 ; m' = m + 2 >= 2 : la queue devient T m *)
| At_rel_g0 L j m : Atteint 1 6 L j -> Atteint 1 6 L (j + m)
| At_rel_g1 L j m : Atteint 1 6 L j -> Atteint 1 6 (L ++ [j + 2]) m
| At_rel_g2 L j m : Atteint 1 6 L j -> Atteint 1 6 (L ++ [j + 2; O]) m
| At_rel_g3 L j m : Atteint 1 6 L j -> Atteint 1 6 (L ++ [j + 2; O; O]) m
(* collision avec un vestige de F8 (VestigeF8) : le vestige  1^(3a) 0 1^c'  existe si la liste [1; 0] T0 de decalage
   cF a pu mourir ; trou g <= 3 : relecture ; 4 a 7 zeros et liste sans bloc vide : regle A exacte *)
| At_vest_g L j g cF a c' : Atteint 1 6 L j -> g <= 3 -> vestige_de cF a c' -> Atteint 1 cF [1%nat; O] O ->
    Atteint 1 c' (L ++ relecture g j a) O                                  (* vestige_relecture *)
| At_vest_n4 L j cF a c' : Atteint 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint 1 cF [1%nat; O] O ->
    Atteint 1 c' (L ++ [j; a + 2]) O                                       (* vestige_n4 *)
| At_vest_n5 L j cF a c' : Atteint 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint 1 cF [1%nat; O] O ->
    Atteint 1 c' (L ++ [j; 2; a]) O                                        (* vestige_n5 *)
| At_vest_n6 L j cF a c' : Atteint 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint 1 cF [1%nat; O] O ->
    Atteint 1 c' (L ++ [j; 2; O; a]) O                                     (* vestige_n6 *)
| At_vest_n7 L j cF a c' : Atteint 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint 1 cF [1%nat; O] O ->
    Atteint 1 c' (L ++ [j; 2; O; O; a]) O                                  (* vestige_n7 *)
(* naissance de c = 2 (carte F10, BANC SEULEMENT) : compteur c = 7, trou 2, vestige du decalage 6, j >= 2 *)
| At_F10_7 L j : Atteint 1 7 L j -> 2 <= j -> Atteint 1 6 [1%nat; O] O ->
    Atteint 1 2 (L ++ [j; 1%nat; 1%nat; O; 1%nat; 2; O]) 3
(* reveil d'une liste figee (F22) : un compteur (marque quelconque) a un trou regulier (c, g) d'une liste figee
   1^(3 y1 + 4) blocks Y' 0 1^(cF + 3 jF) ; la liste figee fait un passage et repart (ReveilIrregulier.reveil_k_m,
   enonce pour jF = 0 ; jF quelconque : Regles.core_g, SUPPOSE) *)
| At_reveil k c g L j y1 Y' cF jF F1 j1 : Atteint (S k) c L j -> regulier c g ->
    Atteint 1 cF (O :: S y1 :: Y') jF -> pas Y' jF F1 j1 -> Atteint 1 cF F1 j1

with Remontee : list nat -> Prop :=
(* le fond de Phi (Phi.phi, FondReel3.fond_relique : liste gelee [2; 2; 2] et reliquat 1^6) *)
| Rm_phi : Remontee [2; 2; 2; O; O; O; 1%nat]
(* la couche d'un reveil regulier (c, g), rendue par le fond : le compteur qui a heurte (liste L, queue j, apres la
   regle B emboitee : coll L j L' j') et la marque fondue 1^(3 y1 + 4) de la liste figee heurtee *)
| Rm_couche k c g L j L' j' y1 Y' cF jF : Atteint (S k) c L j -> regulier c g -> coll L j L' j' ->
    Atteint 1 cF (O :: S y1 :: Y') jF -> Remontee (liste_reveil_m y1 L' j' c g)
| Rm_couche_7_1 k L j L' j' y1 Y' cF jF : Atteint (S k) 7 L j -> coll L j L' j' ->
    Atteint 1 cF (O :: S y1 :: Y') jF -> Remontee (L' ++ [j' + 1])                   (* second fond de (7, 1) *)
| Rm_couche_7_3 k L j L' j' y1 Y' cF jF : Atteint (S k) 7 L j -> coll L j L' j' ->
    Atteint 1 cF (O :: S y1 :: Y') jF -> Remontee (L' ++ [j'; 1%nat; O])            (* second fond de (7, 3) *)
(* collision c = 6 avec un reliquat 1^3 (debris d'une piece mur_k 1) : lu comme le chiffre 1, sans queue *)
| Rm_rel1_g1 L j : Atteint 1 6 L j -> Remontee (L ++ [j + 2; 1%nat])
| Rm_rel1_g2 L j : Atteint 1 6 L j -> Remontee (L ++ [j + 2; O; 1%nat])
| Rm_rel1_g3 L j : Atteint 1 6 L j -> Remontee (L ++ [j + 2; O; O; 1%nat]).

(* ---------- 2. Les restes nes d'un niveau mort, AVEC les zeros que la mort laisse surement ----------
   Un compteur de l'invariant a n >= 4 zeros devant lui ; la mort par bloc vide n'en consomme aucun (k' = 0 dans
   FondReel.debut_bloc_vide), la mort en [1; 0] en consomme jusqu'a 4 (k' = 4 dans debut_10 : le vestige n'a aucun zero
   garanti), un compteur de remontee a  0 0  puis les debris (ReveilGeneral.fond_reveil_6). Sans ces zeros, le banc
   (seance 13, 40 cases) trouve 25 arrets, tous avec une liste figee collee a un debris de piece. *)
Inductive ResteN : list Sym -> Prop :=
(* liste figee d'un compteur  0 :: y1 :: Y'  (y1 >= 1) a marque 1, mort par bloc vide en tete, avec sa queue
   (Plongee.fin_niveau_bloc_vide_g, forme FondReel.reste_vide) *)
| RN_figee c y1 Y' j : offset c -> Atteint 1 c (O :: S y1 :: Y') j ->
    ResteN ([1]^^(3 * S y1 + 4) ++ blocks Y' ++ [0] ++ [1]^^(c + 3 * j) ++ [0]^^4)
(* liste [0] a marque 1 : la marque fond avec la queue (meme lemme, Y = []) *)
| RN_figee0 c j : offset c -> Atteint 1 c [O] j -> ResteN ([1]^^(4 + c + 3 * j) ++ [0]^^4)
(* compteur de remontee  0 :: y1 :: Y'  mort au fond (queue vide) *)
| RN_remontee y1 Y' : Remontee (O :: S y1 :: Y') -> ResteN ([1]^^(3 * S y1 + 4) ++ blocks Y' ++ [0;0])
(* vestige de F8 d'une mort en [1; 0] T0 de decalage cF, avec son zero de tete (VestigeF8.reveil_p_10_vestige) *)
| RN_vestige cF a c' : vestige_de cF a c' -> Atteint 1 cF [1%nat; O] O ->
    ResteN ([0] ++ [1]^^(3 * a) ++ [0] ++ [1]^^c')
(* sortie de jonction de la liste de remontee [1] (Jonction.jonction_1, FondReel2.SortieJonction) *)
| RN_j7 : Remontee [1%nat] -> ResteN ([1]^^7)
(* motif du depart  1^6 0 0 1^6 0 1^7  : un debris 1^6 suivi, a un seul zero, du vestige de c = 6 (1^6 0 1^7) ; vu 3 fois
   dans les 44 981 vrais contextes (passage 2, pas 2 687, 241 534, 241 693). Ce n'est pas un reliquat de Phi : il nait
   au pas 1 470, juste apres le premier domino, et DebutMotif.retour_motif le prouve par calcul fixe (depuis le ruban
   vide, retour [2] T2 decalage 6 au pas 2 687 avec ce motif dans son contexte). Reste du depart, comme At_domino
   (ajout Opus, 16 decembre). *)
| RN_phi_motif : ResteN ([1]^^6 ++ [0] ++ [0] ++ [1]^^6 ++ [0] ++ [1]^^7).

(* ---------- 3. La pile des strates ---------- *)
Inductive CtxNW : list Sym -> Prop :=
| CN_fin a ps : CtxNW ([0]^^a ++ debris ps)
| CN_strate a ps b w : ResteN b -> CtxNW w -> CtxNW ([0]^^a ++ debris ps ++ b ++ w).

Definition CtxN (n : nat) (R : side) : Prop := exists w, CtxNW ([0]^^n ++ w) /\ R = w *> const 0.

(* ---------- 4. Lemmes de base ---------- *)
Lemma CtxNW_nil : CtxNW [].
Proof. exact (CN_fin 0 []). Qed.

Lemma CtxNW_zeros a : CtxNW ([0]^^a).
Proof. assert (H := CN_fin a []). cbn [debris] in H. rewrite app_nil_r in H. exact H. Qed.

Lemma CtxN_vide n : CtxN n (const 0).
Proof. exists (@nil Sym). split; [rewrite app_nil_r; exact (CtxNW_zeros n) | reflexivity]. Qed.

Lemma CtxNW_plus u : CtxNW u -> CtxNW (0 :: u).
Proof.
  intros H. destruct H as [a ps | a ps b w Hb Hw].
  - exact (CN_fin (S a) ps).
  - exact (CN_strate (S a) ps b w Hb Hw).
Qed.

Lemma CtxN_plus n R : CtxN n R -> CtxN (S n) R.
Proof. intros [w [Hw E]]. exists w. split; [| exact E]. cbn [lpow app]. apply CtxNW_plus. exact Hw. Qed.

(* Un reste ne, puis m zeros, puis un contexte : un contexte (c'est ce qu'une plongee laisse). *)
Lemma CtxN_reste n b m R : ResteN b -> CtxN m R -> CtxN n (b *> [0]^^m *> R).
Proof.
  intros Hb [w [Hw E]]. exists (b ++ [0]^^m ++ w). split.
  - assert (H := CN_strate n [] b ([0]^^m ++ w) Hb Hw). cbn [debris app] in H. exact H.
  - subst R. repeat rewrite Str_app_assoc. reflexivity.
Qed.

Lemma CtxN_debris n ps b m R : ResteN b -> CtxN m R -> CtxN n (debris ps *> b *> [0]^^m *> R).
Proof.
  intros Hb [w [Hw E]]. exists (debris ps ++ b ++ [0]^^m ++ w). split.
  - exact (CN_strate n ps b ([0]^^m ++ w) Hb Hw).
  - subst R. repeat rewrite Str_app_assoc. reflexivity.
Qed.

(* ---------- 5. Le lien avec Assemblage.Ctx : tout contexte ne est un contexte de la grammaire ---------- *)
Lemma Image_app u v : Image u -> Image v -> Image (u ++ v).
Proof.
  intros Hu Hv. induction Hu as [| w Hw IH | m w Hw IH].
  - exact Hv.
  - exact (Im_zero _ IH).
  - repeat rewrite <- app_assoc. exact (Im_ilot m _ IH).
Qed.

Lemma Image_debris_piece p : Image (debris_piece p).
Proof.
  destruct p as [| m | m]; cbn [debris_piece].
  - exact (Im_zero _ (Im_zero _ (Im_zero _ Im_vide))).
  - destruct m as [| m].
    + exact (Im_zero _ (Im_zero _ (Im_zero _ Im_vide))).
    + exact (Im_ilot m _ (Im_zero _ (Im_zero _ Im_vide))).
  - destruct m as [| m].
    + exact (Im_zero _ (Im_ilot 0 [] Im_vide)).
    + exact (Im_ilot m _ (Im_ilot 0 [] Im_vide)).
Qed.

Lemma Image_debris ps : Image (debris ps).
Proof.
  induction ps as [| p ps IH]; cbn [debris].
  - exact Im_vide.
  - apply Image_app; [exact IH | apply Image_debris_piece].
Qed.

Lemma Image_blocks Y : Image (blocks Y).
Proof.
  induction Y as [| x Y IH]; cbn [blocks blk].
  - exact Im_vide.
  - destruct x as [| x].
    + exact (Im_zero _ IH).
    + exact (Im_ilot x _ IH).
Qed.

Lemma CtxW_image u w : Image u -> CtxW w -> CtxW (u ++ w).
Proof.
  intros Hu Hw. destruct Hw as [w' Hw' | a b w' Ha Hb Hw'].
  - exact (C_fin _ (Image_app _ _ Hu Hw')).
  - replace (u ++ a ++ b ++ w') with ((u ++ a) ++ b ++ w') by (repeat rewrite <- app_assoc; reflexivity).
    exact (C_suite _ b w' (Image_app _ _ Hu Ha) Hb Hw').
Qed.

Lemma Queue_offset c j : offset c -> Queue ([1]^^(c + 3 * j)).
Proof. intros [E | [E | E]]; subst c; constructor. Qed.

Lemma ResteN_suite A b w : Image A -> ResteN b -> CtxW w -> CtxW (A ++ b ++ w).
Proof.
  intros HA Hb Hw. destruct Hb as [c y1 Y' j Hc HA' | c j Hc HA' | y1 Y' HR | cF a c' Hv HA' | HR | ].
  - repeat rewrite <- app_assoc.
    replace ([1]^^(3 * S y1 + 4) ++ blocks Y' ++ [0] ++ [1]^^(c + 3 * j) ++ [0]^^4 ++ w)
      with (([1]^^(3 * S y1 + 4) ++ blocks Y' ++ [0] ++ [1]^^(c + 3 * j)) ++ ([0]^^4 ++ w))
      by (repeat rewrite <- app_assoc; reflexivity).
    apply (C_suite A _ _ HA); [| exact (CtxW_image _ _ (Image_zeros 4) Hw)].
    replace (3 * S y1 + 4) with (4 + 3 * S y1) by lia.
    exact (R_figee y1 Y' _ (Queue_offset c j Hc)).
  - rewrite <- app_assoc.
    apply (C_suite A _ _ HA); [| exact (CtxW_image _ _ (Image_zeros 4) Hw)].
    destruct Hc as [E | [E | E]]; subst c.
    + replace (4 + 6 + 3 * j) with (5 + (5 + 3 * j)) by lia. exact (R_j5 _).
    + replace (4 + 7 + 3 * j) with (5 + (6 + 3 * j)) by lia. exact (R_j5 _).
    + replace (4 + 2 + 3 * j) with (5 + (1 + 3 * j)) by lia. exact (R_j5 _).
  - repeat rewrite <- app_assoc.
    apply (C_suite A ([1]^^(3 * S y1 + 4)) (blocks Y' ++ [0;0] ++ w) HA).
    + replace (3 * S y1 + 4) with (5 + (3 * y1 + 2)) by lia. exact (R_j5 _).
    + apply (CtxW_image _ _ (Image_blocks Y')). exact (CtxW_image _ _ (Image_zeros 2) Hw).
  - apply (C_suite A _ w HA); [| exact Hw].
    assert (Hc' : offset c') by (apply (vestige_de_c' cF a c'); exact Hv).
    assert (HQ := Queue_offset c' 0 Hc'). replace (c' + 3 * 0) with c' in HQ by lia.
    exact (R_queue a _ HQ).
  - exact (C_suite A _ w HA R_j7 Hw).
  - (* motif de Phi : 1^6 (reste de jonction R_j5), puis 0 1^6 0 1^7 (queue morte R_queue, m = 2, queue Q7 0) *)
    replace ([1]^^6 ++ [0] ++ [0] ++ [1]^^6 ++ [0] ++ [1]^^7) with ([1]^^(5 + 1) ++ ([0] ++ ([0] ++ [1]^^(3 * 2) ++ [0] ++ [1]^^(7 + 3 * 0))))
      by reflexivity.
    repeat rewrite <- app_assoc.
    apply (C_suite A ([1]^^(5 + 1)) _ HA (R_j5 1)).
    assert (H := C_suite [0] _ w (Im_zero _ Im_vide) (R_queue 2 _ (Q7 0)) Hw).
    repeat rewrite <- app_assoc in H. exact H.
Qed.

Theorem CtxNW_CtxW u : CtxNW u -> CtxW u.
Proof.
  intros H. induction H as [a ps | a ps b w Hb Hw IH].
  - exact (C_fin _ (Image_app _ _ (Image_zeros a) (Image_debris ps))).
  - rewrite app_assoc. exact (ResteN_suite _ b w (Image_app _ _ (Image_zeros a) (Image_debris ps)) Hb IH).
Qed.

Theorem CtxN_Ctx n R : CtxN n R -> Ctx n R.
Proof. intros [w [Hw E]]. exists w. split; [exact (CtxNW_CtxW _ Hw) | exact E]. Qed.

(* ---------- 6. Exemples : les objets reels des passages 2 a 6 sont des restes nes ---------- *)

(* La liste figee de l'entree a 8 zeros de Phi (PhiObstacle.figee8 : compteur mort [0; 1; 1] T0 c = 2) : elle est nee
   du depart [2; 0] T0 c = 2 par un passage (regle B puis regle A). *)
Lemma pas_20 : pas [2; O] O [O; 1%nat; 1%nat] O.
Proof.
  change [2; O] with ([] ++ S (S O) :: O :: []).
  change [O; 1%nat; 1%nat] with ([] ++ O :: 1%nat :: [1%nat]).
  apply pas_B; [constructor |]. cbn [bump fst snd].
  change [1%nat] with ([] ++ [1%nat]). apply pas_A. constructor.
Qed.

Lemma Atteint_011 : Atteint 1 2 [O; 1%nat; 1%nat] O.
Proof. exact (At_pas 0 2 _ _ _ _ At_phi12 pas_20). Qed.

Lemma ResteN_figee8 : ResteN (figee8 ++ [0]^^4).
Proof. exact (RN_figee 2 0 [1%nat] 0 (or_intror (or_intror eq_refl)) Atteint_011). Qed.

(* Le vestige 1^12 0 11 (15 412 fois dans la realite) est un reste ne des que [1; 0] T0 c = 7 est atteignable. *)
Lemma ResteN_vestige_7 : Atteint 1 7 [1%nat; O] O -> ResteN ([0] ++ [1]^^12 ++ [0] ++ [1]^^2).
Proof. intros H. exact (RN_vestige 7 4 2 (or_intror (or_introl (conj eq_refl (conj eq_refl eq_refl)))) H). Qed.
