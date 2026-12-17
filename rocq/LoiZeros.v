(* Machine 2 : la loi des zeros dans l'invariant ne de l'histoire (seance Fable 14, 17 decembre 2026, Claude Fable 5.1).

   Mesure (bb6/invariant/seance22/PREPARATION.md) : dans les 44 981 vrais retours au mur, une liste figee ou une queue
   morte est toujours suivie d'au moins 30 zeros (ou de la fin du contexte) ; les plages interieures de zeros ont pour
   longueur 1, 2, 5, 6 ou >= 30, jamais 3, 4, 7 a 29. Le banc a 48 cases (banc48-RESULTATS.md) trouve 96 arrets, TOUS
   avec une plage interieure de 3 a 7 zeros : ce sont les configurations que la loi des zeros doit exclure.

   Ce fichier ne prouve PAS la loi (c'est une course entre deux niveaux voisins, voir PREPARATION.md). Il la met dans
   l'invariant, sous la forme la plus faible qui suffit au banc (8 zeros, marge reelle 30), et dit exactement ce qui
   est prouve et ce qui est suppose :

   1. [mort1 L] : un compteur a marque 1 qui meurt sur place : liste  [1; 0]  (DefsK.fusion_10_k_vide, FondReel.debut_10)
      ou bloc vide en tete  0 :: Y  (Plongee.fin_niveau_bloc_vide_g, FondReel.debut_bloc_vide).
   2. [LoiZeros] : l'HYPOTHESE NOMMEE. Tout retour au mur atteint depuis le ruban vide dont la liste est [mort1] a au
      moins 8 zeros apres sa queue. Jamais prouvee ; aucun lemme ne l'utilise comme axiome (pas de [Axiom], pas de
      [Admitted]) : elle est un [Definition] de type Prop, et les enonces qui en dependent la prennent en premisse.
   3. [Atteint8] / [Remontee8] : copie de CtxNaissance.Atteint / Remontee ou les constructeurs de COLLISION a marque 1
      (At_rel_g0 a g3, At_vest_g, At_F10_7) exigent  ~ mort1 L  : sous la loi des zeros un compteur mort a 8 zeros devant
      lui, il ne peut pas etre a un trou g <= 3 d'un reliquat (c'est la seule consequence de la loi sur les listes).
      Les autres hypotheses  ~ mort1  sont justifiees par des lemmes : nz L (At_vest_n4 a n7) et coll L j L' j'
      (Rm_couche, lemme coll_pas_mort1 ci-dessous) excluent deja mort1.
      Theoreme [Atteint8_Atteint] : Atteint8 implique Atteint (et Remontee8 implique Remontee) : rien de nouveau n'est
      atteint, la loi MAUVAIS (LoiMauvais.atteint_pas_mv) reste valable (pas_atteint8_1_7, pas_atteint8_1_2).
   4. [ResteC] : les COEURS des restes nes (ResteN sans ses zeros de fin), sur Atteint8 ; [CtxNW8] : la pile des strates
      0^a debris ps coeur 0^8  (huit zeros apres chaque coeur) ; [CtxN8 n R] comme CtxNaissance.CtxN.
      Theoremes : ResteC_ResteN (un coeur plus z <= 4 zeros est un ResteN), CtxNW8_CtxNW, CtxN8_CtxN, CtxN8_Ctx : tout
      contexte a huit zeros est un contexte ne, donc un contexte de la grammaire (Assemblage.Ctx).
   5. Propagation, ce qui est prouve : la mort par bloc vide d'un compteur a n >= 8 zeros devant lui (le cas le plus
      frequent : 60 des 95 naissances relevees) laisse  1 0 0  puis le coeur de la liste figee, puis les n zeros, puis le
      contexte : si ce contexte etait CtxN8 (n - 8), le ruban droit du debut de plongee est CtxN8 0 (mort_bloc_vide_ctx8,
      aucun zero consomme : Plongee.fin_niveau_bloc_vide_g). La remontee nee sous un mur de p >= 2 passages ordinaires a
      3p + 2 >= 8 zeros devant ses debris (naissance_remontee_8, d'apres Budget.fond_rstack_11_plein).
      Ce qui n'est PAS prouve : que n >= 8 au moment de la mort (c'est LoiZeros) ; que p >= 2 (duree du niveau mange).

   Miroir Python : bb6/invariant/seance22/naissance8.py. Aucune definition validee n'est modifiee. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee DefsK FermetureK PlongeeK Jonction ReveilGeneral VestigeF8 Budget Assemblage PhiObstacle
  CtxNaissance LoiMauvais.

(* ---------- 1. La mort sur place a marque 1 ---------- *)
Definition mort1 (L : list nat) : Prop := L = [1%nat; O] \/ exists Y, L = O :: Y.

(* Longueurs : une egalite de listes  L ++ (au moins un chiffre) = [0]  ou  = []  est impossible des que les longueurs
   ne concordent pas. *)
Ltac longueur E := apply (f_equal (@length nat)) in E; cbn in E; rewrite ?length_app in E; cbn in E; lia.

Lemma nz_pas_mort1 L : nz L -> ~ mort1 L.
Proof.
  intros Hnz [E | [Y E]]; subst L.
  - inversion Hnz; subst. match goal with HL : Forall _ [O] |- _ => inversion HL; lia end.
  - inversion Hnz; lia.
Qed.

Lemma coll_pas_mort1 L j L' j' : coll L j L' j' -> ~ mort1 L.
Proof.
  intros H. destruct H as [Ls j0 Hnz | P m X j0 L'0 j'0 HP _].
  - exact (nz_pas_mort1 _ Hnz).
  - intros Hm. destruct P as [| p P]; cbn in Hm.
    + destruct Hm as [E | [Y E]]; injection E; intros; lia.
    + inversion HP; subst. destruct Hm as [E | [Y E]]; [longueur E | injection E as E1 E2; lia].
Qed.

(* ---------- 2. La loi des zeros : hypothese nommee, jamais prouvee ---------- *)
(* Tout retour au mur atteint depuis le ruban vide (c0) dont la liste meurt sur place a au moins huit zeros apres sa
   queue : le ruban apres la queue commence par 0^8. (Enonce par egalite de rubans pour ne pas dependre du decoupage
   n / R, qui n'est pas unique.) Mesure reelle : 30. *)
Definition LoiZeros : Prop :=
  forall W c L j n R, c0 -->* retour_g W c L j n R -> mort1 L -> exists R', [0]^^n *> R = [0]^^8 *> R'.

(* ---------- 3. Les compteurs atteignables sans collision d'un compteur mort ---------- *)
Inductive Atteint8 : nat -> nat -> list nat -> nat -> Prop :=
| A8_domino : Atteint8 1 6 [3; O] O
| A8_phi1 : Atteint8 1 2 [1%nat; 4; O] O
| A8_phi : Atteint8 1 7 [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2] 6
| A8_phi12 : Atteint8 1 2 [2; O] O
| A8_phi8 : Atteint8 1 2 [2; 3; 1%nat; O] O
| A8_pas k c L j L' j' : Atteint8 (S k) c L j -> pas L j L' j' -> Atteint8 1 c L' j'
| A8_E1 c Z j : Atteint8 1 c (1%nat :: O :: 1%nat :: Z) j -> headok Z -> Atteint8 3 c Z j
| A8_fusion10 k c x X' j : Atteint8 (S k) c (1%nat :: O :: x :: X') j -> Atteint8 (x + 2) c X' j
| A8_pont_bloc m c y Y' j : Atteint8 (S (S m)) c (O :: S y :: Y') j -> Atteint8 (y + 2) c Y' j
| A8_pont_00 m c Y' j : Atteint8 (S (S m)) c (O :: O :: Y') j -> Atteint8 1 c Y' j
| A8_jonction Ls Ls' j' : Remontee8 Ls -> vide Ls Ls' j' -> Atteint8 1 6 Ls' j'
(* collisions a marque 1 : interdites a un compteur mort (LoiZeros) *)
| A8_rel_g0 L j m : Atteint8 1 6 L j -> ~ mort1 L -> Atteint8 1 6 L (j + m)
| A8_rel_g1 L j m : Atteint8 1 6 L j -> ~ mort1 L -> Atteint8 1 6 (L ++ [j + 2]) m
| A8_rel_g2 L j m : Atteint8 1 6 L j -> ~ mort1 L -> Atteint8 1 6 (L ++ [j + 2; O]) m
| A8_rel_g3 L j m : Atteint8 1 6 L j -> ~ mort1 L -> Atteint8 1 6 (L ++ [j + 2; O; O]) m
| A8_vest_g L j g cF a c' : Atteint8 1 6 L j -> ~ mort1 L -> g <= 3 -> vestige_de cF a c' -> Atteint8 1 cF [1%nat; O] O ->
    Atteint8 1 c' (L ++ relecture g j a) O
| A8_vest_n4 L j cF a c' : Atteint8 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint8 1 cF [1%nat; O] O ->
    Atteint8 1 c' (L ++ [j; a + 2]) O
| A8_vest_n5 L j cF a c' : Atteint8 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint8 1 cF [1%nat; O] O ->
    Atteint8 1 c' (L ++ [j; 2; a]) O
| A8_vest_n6 L j cF a c' : Atteint8 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint8 1 cF [1%nat; O] O ->
    Atteint8 1 c' (L ++ [j; 2; O; a]) O
| A8_vest_n7 L j cF a c' : Atteint8 1 6 L j -> nz L -> vestige_de cF a c' -> Atteint8 1 cF [1%nat; O] O ->
    Atteint8 1 c' (L ++ [j; 2; O; O; a]) O
| A8_F10_7 L j : Atteint8 1 7 L j -> ~ mort1 L -> 2 <= j -> Atteint8 1 6 [1%nat; O] O ->
    Atteint8 1 2 (L ++ [j; 1%nat; 1%nat; O; 1%nat; 2; O]) 3
(* reveil : le compteur qui heurte satisfait coll (ReveilIrregulier.reveil_k_m), donc n'est pas mort (coll_pas_mort1) *)
| A8_reveil k c g L j y1 Y' cF jF F1 j1 : Atteint8 (S k) c L j -> ~ mort1 L -> regulier c g ->
    Atteint8 1 cF (O :: S y1 :: Y') jF -> pas Y' jF F1 j1 -> Atteint8 1 cF F1 j1

with Remontee8 : list nat -> Prop :=
| R8_phi : Remontee8 [2; 2; 2; O; O; O; 1%nat]
| R8_couche k c g L j L' j' y1 Y' cF jF : Atteint8 (S k) c L j -> regulier c g -> coll L j L' j' ->
    Atteint8 1 cF (O :: S y1 :: Y') jF -> Remontee8 (liste_reveil_m y1 L' j' c g)
| R8_couche_7_1 k L j L' j' y1 Y' cF jF : Atteint8 (S k) 7 L j -> coll L j L' j' ->
    Atteint8 1 cF (O :: S y1 :: Y') jF -> Remontee8 (L' ++ [j' + 1])
| R8_couche_7_3 k L j L' j' y1 Y' cF jF : Atteint8 (S k) 7 L j -> coll L j L' j' ->
    Atteint8 1 cF (O :: S y1 :: Y') jF -> Remontee8 (L' ++ [j'; 1%nat; O])
| R8_rel1_g1 L j : Atteint8 1 6 L j -> ~ mort1 L -> Remontee8 (L ++ [j + 2; 1%nat])
| R8_rel1_g2 L j : Atteint8 1 6 L j -> ~ mort1 L -> Remontee8 (L ++ [j + 2; O; 1%nat])
| R8_rel1_g3 L j : Atteint8 1 6 L j -> ~ mort1 L -> Remontee8 (L ++ [j + 2; O; O; 1%nat]).

Scheme Atteint8_mut := Induction for Atteint8 Sort Prop
  with Remontee8_mut := Induction for Remontee8 Sort Prop.

Theorem Atteint8_Atteint k c L j : Atteint8 k c L j -> Atteint k c L j.
Proof.
  revert k c L j. apply (Atteint8_mut (fun k c L j _ => Atteint k c L j) (fun Ls _ => Remontee Ls)); intros;
    first [ exact At_domino | exact At_phi1 | exact At_phi | exact At_phi12 | exact At_phi8 | exact Rm_phi
          | eapply At_pas; eassumption | eapply At_E1; eassumption | eapply At_fusion10; eassumption
          | eapply At_pont_bloc; eassumption | eapply At_pont_00; eassumption | eapply At_jonction; eassumption
          | eapply At_rel_g0; eassumption | eapply At_rel_g1; eassumption | eapply At_rel_g2; eassumption
          | eapply At_rel_g3; eassumption | eapply At_vest_g; eassumption | eapply At_vest_n4; eassumption
          | eapply At_vest_n5; eassumption | eapply At_vest_n6; eassumption | eapply At_vest_n7; eassumption
          | eapply At_F10_7; eassumption | match goal with H : Atteint (S _) ?c _ _, r : regulier ?c _ |- _ => eapply (At_reveil _ _ _ _ _ _ _ _ _ _ _ H r); eassumption end
          | match goal with H : Atteint (S _) ?c ?L ?j, r : regulier ?c _, hc : coll ?L ?j _ _ |- _ => eapply (Rm_couche _ _ _ _ _ _ _ _ _ _ _ H r hc); eassumption end | eapply Rm_couche_7_1; eassumption | eapply Rm_couche_7_3; eassumption
          | eapply Rm_rel1_g1; eassumption | eapply Rm_rel1_g2; eassumption | eapply Rm_rel1_g3; eassumption ].
Qed.

Theorem Remontee8_Remontee Ls : Remontee8 Ls -> Remontee Ls.
Proof.
  revert Ls. apply (Remontee8_mut (fun k c L j _ => Atteint k c L j) (fun Ls _ => Remontee Ls)); intros;
    first [ exact At_domino | exact At_phi1 | exact At_phi | exact At_phi12 | exact At_phi8 | exact Rm_phi
          | eapply At_pas; eassumption | eapply At_E1; eassumption | eapply At_fusion10; eassumption
          | eapply At_pont_bloc; eassumption | eapply At_pont_00; eassumption | eapply At_jonction; eassumption
          | eapply At_rel_g0; eassumption | eapply At_rel_g1; eassumption | eapply At_rel_g2; eassumption
          | eapply At_rel_g3; eassumption | eapply At_vest_g; eassumption | eapply At_vest_n4; eassumption
          | eapply At_vest_n5; eassumption | eapply At_vest_n6; eassumption | eapply At_vest_n7; eassumption
          | eapply At_F10_7; eassumption | match goal with H : Atteint (S _) ?c _ _, r : regulier ?c _ |- _ => eapply (At_reveil _ _ _ _ _ _ _ _ _ _ _ H r); eassumption end
          | match goal with H : Atteint (S _) ?c ?L ?j, r : regulier ?c _, hc : coll ?L ?j _ _ |- _ => eapply (Rm_couche _ _ _ _ _ _ _ _ _ _ _ H r hc); eassumption end | eapply Rm_couche_7_1; eassumption | eapply Rm_couche_7_3; eassumption
          | eapply Rm_rel1_g1; eassumption | eapply Rm_rel1_g2; eassumption | eapply Rm_rel1_g3; eassumption ].
Qed.

Corollary pas_atteint8_1_7 : ~ Atteint8 1 7 [1%nat] 1.
Proof. intros H. exact (pas_atteint_1_7 (Atteint8_Atteint _ _ _ _ H)). Qed.

Corollary pas_atteint8_1_2 : ~ Atteint8 1 2 [1%nat] 1.
Proof. intros H. exact (pas_atteint_1_2 (Atteint8_Atteint _ _ _ _ H)). Qed.

(* Le premier domino, Phi avec obstacle et la liste figee de l'entree a 8 zeros restent atteints. *)
Lemma Atteint8_011 : Atteint8 1 2 [O; 1%nat; 1%nat] O.
Proof. exact (A8_pas 0 2 _ _ _ _ A8_phi12 pas_20). Qed.

(* ---------- 4. Les coeurs des restes et la pile a huit zeros ---------- *)
Inductive ResteC : list Sym -> Prop :=
| RC_figee c y1 Y' j : offset c -> Atteint8 1 c (O :: S y1 :: Y') j ->
    ResteC ([1]^^(3 * S y1 + 4) ++ blocks Y' ++ [0] ++ [1]^^(c + 3 * j))
| RC_figee0 c j : offset c -> Atteint8 1 c [O] j -> ResteC ([1]^^(4 + c + 3 * j))
| RC_remontee y1 Y' : Remontee8 (O :: S y1 :: Y') -> ResteC ([1]^^(3 * S y1 + 4) ++ blocks Y')
| RC_vestige cF a c' : vestige_de cF a c' -> Atteint8 1 cF [1%nat; O] O ->
    ResteC ([0] ++ [1]^^(3 * a) ++ [0] ++ [1]^^c')
| RC_j7 : Remontee8 [1%nat] -> ResteC ([1]^^7)
| RC_motif : ResteC ([1]^^6 ++ [0] ++ [0] ++ [1]^^6 ++ [0] ++ [1]^^7).

Inductive CtxNW8 : list Sym -> Prop :=
| C8_fin a ps : CtxNW8 ([0]^^a ++ debris ps)
| C8_strate a ps b w : ResteC b -> CtxNW8 w -> CtxNW8 ([0]^^a ++ debris ps ++ b ++ [0]^^8 ++ w).

Definition CtxN8 (n : nat) (R : side) : Prop := exists w, CtxNW8 ([0]^^n ++ w) /\ R = w *> const 0.

(* Un coeur suivi de ses zeros garantis (4, 4, 2, 0, 0, 0) est un reste ne. *)
Lemma ResteC_ResteN b : ResteC b -> exists z, z <= 4 /\ ResteN (b ++ [0]^^z).
Proof.
  intros H. destruct H as [c y1 Y' j Hc HA | c j Hc HA | y1 Y' HR | cF a c' Hv HA | HR | ].
  - exists 4. split; [lia |]. repeat rewrite <- app_assoc.
    exact (RN_figee c y1 Y' j Hc (Atteint8_Atteint _ _ _ _ HA)).
  - exists 4. split; [lia |]. exact (RN_figee0 c j Hc (Atteint8_Atteint _ _ _ _ HA)).
  - exists 2. split; [lia |]. rewrite <- app_assoc. exact (RN_remontee y1 Y' (Remontee8_Remontee _ HR)).
  - exists O. split; [lia |]. rewrite app_nil_r. exact (RN_vestige cF a c' Hv (Atteint8_Atteint _ _ _ _ HA)).
  - exists O. split; [lia |]. rewrite app_nil_r. exact (RN_j7 (Remontee8_Remontee _ HR)).
  - exists O. split; [lia |]. rewrite app_nil_r. exact RN_phi_motif.
Qed.

Lemma CtxNW_zeros_app m u : CtxNW u -> CtxNW ([0]^^m ++ u).
Proof.
  intros H. induction m as [| m IH]; [exact H |]. cbn [lpow app]. apply CtxNW_plus. exact IH.
Qed.

Theorem CtxNW8_CtxNW u : CtxNW8 u -> CtxNW u.
Proof.
  intros H. induction H as [a ps | a ps b w Hb Hw IH].
  - exact (CN_fin a ps).
  - destruct (ResteC_ResteN b Hb) as [z [Hz HR]].
    replace ([0]^^a ++ debris ps ++ b ++ [0]^^8 ++ w)
      with ([0]^^a ++ debris ps ++ (b ++ [0]^^z) ++ ([0]^^(8 - z) ++ w)).
    + exact (CN_strate a ps _ _ HR (CtxNW_zeros_app (8 - z) w IH)).
    + assert (E8 : [0]^^8 = [0]^^z ++ [0]^^(8 - z)) by (rewrite <- lpow_add; f_equal; lia).
      rewrite E8. repeat rewrite <- app_assoc. reflexivity.
Qed.

Theorem CtxN8_CtxN n R : CtxN8 n R -> CtxN n R.
Proof. intros [w [Hw E]]. exists w. split; [exact (CtxNW8_CtxNW _ Hw) | exact E]. Qed.

Theorem CtxN8_Ctx n R : CtxN8 n R -> Ctx n R.
Proof. intros H. exact (CtxN_Ctx n R (CtxN8_CtxN n R H)). Qed.

(* Lemmes de base, comme pour CtxN. *)
Lemma CtxNW8_zeros a : CtxNW8 ([0]^^a).
Proof. assert (H := C8_fin a []). cbn [debris] in H. rewrite app_nil_r in H. exact H. Qed.

Lemma CtxN8_vide n : CtxN8 n (const 0).
Proof. exists (@nil Sym). split; [rewrite app_nil_r; exact (CtxNW8_zeros n) | reflexivity]. Qed.

Lemma CtxNW8_plus u : CtxNW8 u -> CtxNW8 (0 :: u).
Proof.
  intros H. destruct H as [a ps | a ps b w Hb Hw].
  - exact (C8_fin (S a) ps).
  - exact (C8_strate (S a) ps b w Hb Hw).
Qed.

Lemma CtxNW8_zeros_app m u : CtxNW8 u -> CtxNW8 ([0]^^m ++ u).
Proof.
  intros H. induction m as [| m IH]; [exact H |]. cbn [lpow app]. apply CtxNW8_plus. exact IH.
Qed.

Lemma CtxN8_plus n R : CtxN8 n R -> CtxN8 (S n) R.
Proof. intros [w [Hw E]]. exists w. split; [| exact E]. cbn [lpow app]. apply CtxNW8_plus. exact Hw. Qed.

(* Un coeur, puis m >= 8 zeros, puis un contexte dont les m - 8 zeros de tete sont deja comptes : un contexte a huit
   zeros. C'est la forme que laisse une mort sans zero consomme. *)
Lemma CtxN8_debris n ps b m R : ResteC b -> 8 <= m -> CtxN8 (m - 8) R -> CtxN8 n (debris ps *> b *> [0]^^m *> R).
Proof.
  intros Hb Hm [w [Hw E]]. exists (debris ps ++ b ++ [0]^^8 ++ [0]^^(m - 8) ++ w). split.
  - exact (C8_strate n ps b ([0]^^(m - 8) ++ w) Hb Hw).
  - subst R. repeat rewrite Str_app_assoc.
    assert (Em : [0]^^m = [0]^^8 ++ [0]^^(m - 8)) by (rewrite <- lpow_add; f_equal; lia).
    rewrite Em, Str_app_assoc. reflexivity.
Qed.

Lemma CtxN8_reste n b m R : ResteC b -> 8 <= m -> CtxN8 (m - 8) R -> CtxN8 n (b *> [0]^^m *> R).
Proof.
  intros Hb Hm H. assert (H' := CtxN8_debris n [] b m R Hb Hm H). cbn [debris] in H'. exact H'.
Qed.

(* ---------- 5. Propagation : ce que la loi donne, une fois ses huit zeros supposes ---------- *)

(* La mort par bloc vide (le cas le plus frequent) d'un compteur  0 :: S y1 :: Y'  a n zeros devant lui ne consomme
   aucun zero (Plongee.fin_niveau_bloc_vide_g) : le ruban droit au debut de la plongee est  1 0 0  puis le coeur de la
   liste figee, puis les n zeros, puis le contexte R. *)
Lemma mort_bloc_vide_exact W c (Hc : offset c) y1 Y' j n R : headok Y' ->
  retour_g W c (O :: S y1 :: Y') j n R -->+
  W <{{A}} [1;0;0] *> [1]^^(3 * S y1 + 4) *> blocks Y' *> [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R.
Proof.
  intros HY.
  assert (Hh : headok (S y1 :: Y')) by (cbn; lia).
  destruct (fin_niveau_bloc_vide_g W c Hc (S y1 :: Y') j n R Hh) as [R' [E H]].
  rewrite blocks_cons in E. unfold qz in E.
  replace (3 * S y1) with (S (3 * y1 + 2)) in E by lia. cbn [lpow] in E.
  repeat rewrite Str_app_assoc in E. cbn in E. injection E as E'. subst R'.
  replace (3 * S y1 + 4) with (5 + (3 * y1 + 2)) by lia. rewrite (lpow_add _ 5 (3 * y1 + 2)), Str_app_assoc.
  exact H.
Qed.

(* Sous les huit zeros (n >= 8), si le contexte derriere les zeros est CtxN8 (n - 8), le debut de plongee a un ruban droit
   1 0 0 suivi d'un contexte CtxN8 0 : la strate nee a bien ses huit zeros. *)
Theorem mort_bloc_vide_ctx8 W c (Hc : offset c) y1 Y' j n R : headok Y' -> Atteint8 1 c (O :: S y1 :: Y') j ->
  8 <= n -> CtxN8 (n - 8) R ->
  exists r0, retour_g W c (O :: S y1 :: Y') j n R -->+ W <{{A}} [1;0;0] *> r0 /\ CtxN8 0 r0.
Proof.
  intros HY HA Hn HR.
  exists ([1]^^(3 * S y1 + 4) *> blocks Y' *> [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R). split.
  - exact (mort_bloc_vide_exact W c Hc y1 Y' j n R HY).
  - assert (H := CtxN8_reste 0 _ n R (RC_figee c y1 Y' j Hc HA) Hn HR).
    repeat rewrite Str_app_assoc in H. exact H.
Qed.

(* La remontee nee sous un mur neuf de p passages ordinaires a 3p + 2 zeros devant ses debris (Budget.fond_rstack_11_plein) :
   huit des que p >= 2. Ce que la loi exige du niveau mange, c'est p >= 2 (reel : p >= 10). *)
Theorem naissance_remontee_8 B' L'' p W' : 2 <= p ->
  MurK (rstack L'' (B' <* [0;0]) <* [1;1] <* [1]^^(3 * p)) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    B' {{A}}> [0;1;1;1;1] *> blocks L'' *> [0]^^8 *> [0]^^(3 * p + 2 - 8) *> debris qs *> r.
Proof.
  intros Hp HM. destruct (fond_rstack_11_plein B' L'' p W' HM) as [qs H]. exists qs. intros r.
  specialize (H r). rewrite zeros_add. replace (8 + (3 * p + 2 - 8)) with (3 * p + 2) by lia. exact H.
Qed.

(* ---------- 6. Ce que la loi exclut dans les listes : le reste de la liste [0] ----------
   Dans le depliage borne (bb6/invariant/seance22/origine_figee0.py), les 6 niveaux qui meurent en [0] naissent tous d'une
   collision (At_rel_g1, At_rel_g3, At_vest_g) appliquee au compteur MORT  [1; 0] T0  de decalage 6 : Atteint8 les interdit.
   Il reste deux voies dans Atteint8, jamais vues dans la realite : le reveil d'une liste figee a corps vide
   (Atteint8 1 cF [0; S y1] jF, puis pas [] jF [jF] 0 : [0] si jF = 0) et la jonction d'une remontee [2] (vide [2] [0] 0 ;
   [2] = [y1] vient de Rm_couche (7, 1) avec y1 = 2, alors que toutes les listes figees reelles ont y1 = 1).
   Le lemme suivant delimite exactement ces voies : une liste [0] atteinte a marque 1 vient d'un passage de la liste vide
   (A8_pas ou A8_reveil, regle A), d'un pont 0 0 (A8_pont_00) ou d'une jonction (A8_jonction) ; jamais d'une collision. *)
Lemma pas_vide_cible L j j' : pas L j [O] j' -> L = [] /\ j = O /\ j' = O.
Proof.
  intros H. inversion H; subst.
  - match goal with E : ?Ls ++ [_] = [O] |- _ =>
      destruct Ls as [| x Ls]; cbn in E; [injection E as E; subst; auto | longueur E] end.
  - match goal with E : _ ++ _ :: _ :: _ = [O] |- _ => longueur E end.
  - match goal with HP : nz [O] |- _ => inversion HP; lia end.
  - match goal with E : ?P ++ _ :: _ = [O] |- _ =>
      destruct P as [| p P]; cbn in E; [injection E as E1 E2; lia | longueur E] end.
Qed.

Lemma vide_cible Ls j' : vide Ls [O] j' -> j' = O.
Proof.
  intros H. inversion H; subst.
  - match goal with Hp : pas _ _ [O] _ |- _ => exact (proj2 (proj2 (pas_vide_cible _ _ _ Hp))) end.
  - match goal with HP : nz [O] |- _ => inversion HP; lia end.
  - reflexivity.
  - match goal with E : _ ++ _ :: _ :: _ = [O] |- _ => longueur E end.
Qed.

(* Une liste  L ++ (un chiffre >= 2, ou au moins deux chiffres)  n'est jamais [0]. *)
Ltac liste_un :=
  match goal with E : ?L ++ _ = [O] |- _ =>
    destruct L as [| x L]; cbn in E; [ first [discriminate E | injection E as E; lia] | longueur E ]
  end.

Theorem atteint8_0 c j : Atteint8 1 c [O] j ->
     (j = O /\ exists k, Atteint8 (S k) c [] O)
  \/ (j = O /\ exists y1 jF, Atteint8 1 c [O; S y1] jF)
  \/ (exists m, Atteint8 (S (S m)) c [O; O; O] j)
  \/ (j = O /\ c = 6 /\ exists Ls, Remontee8 Ls /\ vide Ls [O] O).
Proof.
  intros H. inversion H; subst; try lia.
  - (* passage *) match goal with Hp : pas _ _ [O] _ |- _ => destruct (pas_vide_cible _ _ _ Hp) as [-> [-> ->]] end.
    left. split; [reflexivity |]. eexists. eassumption.
  - (* pont 0 0 *) right; right; left. eexists. eassumption.
  - (* jonction *) match goal with Hv : vide _ [O] _ |- _ => assert (E := vide_cible _ _ Hv); subst end.
    right; right; right. split; [reflexivity |]. split; [reflexivity |]. eexists. eauto.
  - (* collision g0 : L = [0] est mort *) exfalso. match goal with Hm : ~ mort1 [O] |- _ => apply Hm end. right. exists (@nil nat). reflexivity.
  - liste_un.
  - liste_un.
  - liste_un.
  - (* vestige, trou g <= 3 *) match goal with Hg : ?g <= 3 |- _ => destruct g as [| [| [| [| g]]]]; [| | | | lia] end;
      match goal with E : _ ++ relecture _ _ _ = [O] |- _ => cbn in E end; liste_un.
  - liste_un.
  - liste_un.
  - liste_un.
  - liste_un.
  - liste_un.
  - (* reveil *) match goal with Hp : pas _ _ [O] _ |- _ => destruct (pas_vide_cible _ _ _ Hp) as [-> [-> ->]] end.
    right; left. split; [reflexivity |]. eexists; eexists. eassumption.
Qed.
