(* Machine 2 : la loi des zeros sur la LECTURE LONGUE (seance Fable 17, 17 decembre 2026, Claude Fable 5.1).

   Quatre fausses alertes sont venues de lectures ambigues : un meme ruban  W A> 0 1111 (0 1^(3x))* 0 1^(c+3j) 0^n R
   a plusieurs decompositions (W c L j n R) ; une lecture a peu de zeros dont la queue est suivie de 1^x 0 est une
   LECTURE COURTE d'une liste plus longue (LoiZeros2.relecture_g1 a g3). La seance 16 avait ecarte ces lectures par une
   premisse 4 <= n justifiee par un fait mesure (LoiZeros2.LecturesCourtes). Ce fichier remplace le fait mesure par des
   theoremes :

   1. [sans3z L] : la liste n'a jamais trois blocs vides de suite (toute liste PS0 l'est : PS0_sans3z).
   2. [LectureLongue W c L j n R] : aucune lecture (c', L', j', n', R') du MEME ruban, a decalage c' dans {6, 7, 2} et
      liste sans3z, n'a une liste plus longue. C'est la lecture canonique d'un retour.
      Theoreme central [longue_4] : une lecture a n >= 4 zeros (liste sans3z, decalage offset) est TOUJOURS la lecture
      longue, et [longue_unique] : deux lectures longues du meme ruban ont la meme liste et la meme queue.
      Preuve par egalite de rubans : si L' prolongeait L, le bloc suivant de L' devrait lire la queue 1^(c+3j) comme un
      bloc, puis trois des zeros de 0^n comme trois blocs vides (interdit par sans3z), ou une queue 1^(c'+3j') la ou le
      ruban porte encore un zero. Reciproquement [courte_pas_longue], [courte_queue_pas_longue] : une lecture a moins de
      quatre zeros et decalage 6 dont le reste se lit en blocs puis une queue n'est PAS longue (la liste
      L ++ (j + 2) :: 0^g ++ M' est une lecture plus longue du meme ruban : relecture_generale, qui generalise
      LoiZeros2.relecture_g1 a g3). Consequence : la lecture de l'invariant (InvCompteur a marque 1 : PS0, n >= 4) est
      la lecture longue (InvCompteur_longue), et chaque fleche qui rend un retour a n >= 4 rend la lecture longue
      (passage_longue, passage_k_longue, chaineAC_longue, jonction_longue, phi_longue, phi1_longue, relecture_longue) :
      l'invariant n'utilise jamais une lecture courte.
   3. [LoiZeros3] : la loi des zeros sur la lecture longue, sans exception n <= 3 et sans LecturesCourtes : tout retour
      atteint dont la lecture est longue et dont la liste est morte a huit zeros apres sa queue.
      LoiZeros3_LoiZeros2_ps0 : elle donne la conclusion de LoiZeros2 sur toute liste PS0 a decalage offset (ce que
      l'invariant fournit) ; LoiZeros3_retour8, LoiZeros3_inv, mort_bloc_vide_loi3 : les ponts vers les consommateurs.
      Les lectures a moins de quatre zeros qui se prolongent ne sont pas longues (courte_pas_longue) ; celles qui ne se
      prolongent pas sont soumises a la loi comme les autres (la mesure de la seance 17 dit qu'aucune lecture morte
      reelle n'est de cette sorte : longue17.py).
   4. Naissance8b, les cas prouvables : la loi est triviale devant le ruban vide (loi_vide, niveau_vide : un niveau
      entier sur le ruban vide, quel que soit son nombre de passages A) ; budget par le nombre de passages p plutot que
      par a (loi_zeros_niveau_p : n0 >= 8 + 4p suffit, puisque a <= p) ; le second depart fixe de Phi avec obstacle
      [2; 0; 1; 1] c = 6 (pasA_2011, chaineAC_2011, figee_2011_loi : ne avec n0 >= 12, meurt en [0; 1; 2; 1; 0] T0 avec
      n0 - 4 >= 8 zeros).

   Aucune definition validee n'est modifiee ; aucun Axiom, aucun Admitted. Miroir Python : bb6/invariant/seance25/longue17.py. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia Streams.
Import ListNotations.
From Machine2 Require Import Defs Regles PM Plongee F19 DefsK Jonction Budget Collision6 Phi Assemblage CtxNaissance LoiZeros LoiZerosBudget LoiZeros2.

(* ---------- 1. Listes sans trois blocs vides de suite ---------- *)
Fixpoint sans3z (L : list nat) : Prop :=
  match L with
  | O :: O :: O :: _ => False
  | _ :: L' => sans3z L'
  | [] => True
  end.

Lemma sans3z_cons x L : sans3z (x :: L) -> sans3z L.
Proof. destruct x as [| x]; cbn; [destruct L as [| [| y] [| [| z] L]]; cbn; tauto | tauto]. Qed.

Lemma sans3z_app_r A B : sans3z (A ++ B) -> sans3z B.
Proof. induction A as [| a A IH]; intros H; [exact H | apply IH; exact (sans3z_cons a _ H)]. Qed.

Lemma sans3z_nz_app P R : nz P -> sans3z R -> sans3z (P ++ R).
Proof.
  intros HP HR. induction HP as [| p P Hp HP IH]; [exact HR |].
  destruct p as [| p]; [lia |]. cbn. exact IH.
Qed.

(* Ajouter en fin de liste un chiffre >= 1 puis au plus deux blocs vides garde sans3z. *)
Lemma sans3z_app_fin L x k : sans3z L -> 1 <= x -> k <= 2 -> sans3z (L ++ x :: [O]^^k).
Proof.
  intros HL Hx Hk. destruct x as [| x]; [lia |].
  assert (Hfin : sans3z (S x :: [O]^^k)) by (destruct k as [| [| [| k]]]; cbn; auto; lia).
  revert HL. induction L as [| a L IH]; intros HL; [exact Hfin |].
  destruct a as [| a].
  - destruct L as [| [| b] L].
    + exact Hfin.
    + destruct L as [| [| d] L].
      * exact Hfin.
      * cbn in HL. tauto.
      * cbn in HL |- *. apply IH. exact HL.
    + cbn in HL |- *. apply IH. exact HL.
  - cbn in HL |- *. apply IH. exact HL.
Qed.

Scheme PS_mut := Induction for PS Sort Prop with PR_mut := Induction for PR Sort Prop.

(* Une liste PS n'a jamais trois blocs vides de suite ; elle ne commence pas non plus par deux zeros. *)
Lemma PS_sans3z Z : PS Z -> sans3z Z /\ forall Z', Z <> O :: O :: Z'.
Proof.
  revert Z. apply (PS_mut (fun Z _ => sans3z Z /\ forall Z', Z <> O :: O :: Z')
                          (fun R _ => sans3z R /\ forall R', R <> O :: O :: R')).
  - (* PS_intro *) intros P R HP HR [IH1 IH2] Hc. split.
    + apply sans3z_nz_app; assumption.
    + intros Z' E. destruct P as [| p P]; [exact (IH2 Z' E) |]. injection E as E1 _. inversion HP; lia.
  - (* PS_zz *) intros P a HP Ha. split.
    + apply sans3z_nz_app; [exact HP |]. destruct a as [| a]; [lia | exact I].
    + intros Z' E. destruct P as [| p P]; cbn in E; injection E as E1 _; [lia | inversion HP; lia].
  - (* PR_nil *) split; [exact I | intros Z' E; discriminate E].
  - (* PR_sub *) intros Z HZ [IH1 _]. split.
    + destruct Z as [| z Z]; [exact I |]. assert (Hz := PS_head_nz z Z HZ). destruct z as [| z]; [lia |].
      cbn in IH1 |- *. exact IH1.
    + intros R' E. injection E as E1. destruct Z as [| z Z]; [discriminate E1 |].
      injection E1 as E2 _. assert (Hz := PS_head_nz z Z HZ). lia.
Qed.

Theorem PS0_sans3z Z : PS0 Z -> sans3z Z.
Proof.
  intros [H | [Z1 [H E]]]; [exact (proj1 (PS_sans3z Z H)) |]. subst Z.
  destruct (PS_sans3z Z1 H) as [H1 _]. destruct Z1 as [| z1 Z1]; [exact I |].
  assert (Hz := PS_head_nz z1 Z1 H). destruct z1 as [| z1]; [lia |]. cbn in H1 |- *. exact H1.
Qed.

(* ---------- 2. Egalites de rubans : injectivite ---------- *)
Lemma cons_inj (a b : Sym) (X Y : side) : a >> X = b >> Y -> a = b /\ X = Y.
Proof. intros E. split; [exact (f_equal (@Streams.hd Sym) E) | exact (f_equal (@Streams.tl Sym) E)]. Qed.

Lemma str_app_inj (l : list Sym) X Y : l *> X = l *> Y -> X = Y.
Proof. induction l as [| a l IH]; intros E; [exact E | apply IH; exact (proj2 (cons_inj _ _ _ _ E))]. Qed.

(* a uns puis un zero, egal a b uns puis un zero : a = b et les suites coincident. *)
Lemma uns_zero_inj a : forall b (X Y : side), [1]^^a *> 0 >> X = [1]^^b *> 0 >> Y -> a = b /\ X = Y.
Proof.
  induction a as [| a IH]; intros b X Y E; destruct b as [| b]; cbn [lpow app Str_app] in E.
  - split; [reflexivity | exact (proj2 (cons_inj _ _ _ _ E))].
  - exfalso. discriminate (proj1 (cons_inj _ _ _ _ E)).
  - exfalso. discriminate (proj1 (cons_inj _ _ _ _ E)).
  - destruct (IH b X Y (proj2 (cons_inj _ _ _ _ E))) as [E1 E2]. split; [lia | exact E2].
Qed.

(* Le ruban droit d'un retour, apres la marque : blocs, queue, zeros, contexte. *)
Definition droite (c : nat) (L : list nat) (j n : nat) (R : side) : side := blocks L *> qz c j n R.

Lemma conf_inj (W W' r r' : side) : W {{A}}> r = W' {{A}}> r' -> W = W' /\ r = r'.
Proof.
  intros E. injection E as E1 E2 E3. destruct r as [a s]; destruct r' as [a' s']. cbn in E2, E3. subst.
  split; reflexivity.
Qed.

Lemma retour_g_inj W W' c c' L L' j j' n n' R R' :
  retour_g W c L j n R = retour_g W' c' L' j' n' R' -> W = W' /\ droite c L j n R = droite c' L' j' n' R'.
Proof.
  intros E. destruct (conf_inj _ _ _ _ E) as [E1 E2]. split; [exact E1 |].
  exact (str_app_inj [0;1;1;1;1] _ _ E2).
Qed.

(* Le ruban apres les blocs commence toujours par un zero. *)
Lemma droite_zero c L j n R : exists r, droite c L j n R = 0 >> r.
Proof. unfold droite. destruct (blocks_qz_shape L c j n R) as [r E]. exists r. rewrite E. reflexivity. Qed.

Lemma offset_ge2 c : offset c -> 2 <= c.
Proof. intros [E | [E | E]]; lia. Qed.

(* ---------- 3. La lecture longue ---------- *)
(* La lecture « a queue vide » (compteur de remontee, Assemblage.InvRemontee) du meme ruban. *)
Definition remontee_g (W : side) (L : list nat) (n : nat) (R : side) : Q * tape :=
  W {{A}}> [0;1;1;1;1] *> blocks L *> [0]^^n *> R.

(* Une liste qui ne finit pas par un bloc vide (les blocs vides de fin sont des zeros de n, pas des chiffres). *)
Definition fin_nz (L : list nat) : Prop := forall P, L <> P ++ [O].

(* Lecture longue : aucune lecture de compteur a queue (decalage 6, 7 ou 2, liste sans3z) du meme ruban n'a une liste
   plus longue, et aucune lecture a queue vide (liste sans3z ne finissant pas par un bloc vide, au moins un zero) n'a
   une liste plus longue que L plus un chiffre (la queue 1^(3x) lue comme un chiffre est la meme lecture). *)
Definition LectureLongue (W : side) (c : nat) (L : list nat) (j n : nat) (R : side) : Prop :=
  offset c /\ sans3z L /\
  (forall c' L' j' n' R', offset c' -> sans3z L' -> retour_g W c L j n R = retour_g W c' L' j' n' R' ->
    length L' <= length L) /\
  (forall L' n' R', sans3z L' -> fin_nz L' -> 1 <= n' -> retour_g W c L j n R = remontee_g W L' n' R' ->
    length L' <= length L + 1).

(* Le coeur : quatre zeros puis n'importe quoi ne se lisent jamais comme des blocs sans trois blocs vides de suite
   termines par une queue de decalage 6, 7 ou 2. *)
Lemma zeros4_pas_blocs c' j' n' R' : offset c' -> forall M n R, 4 <= n -> sans3z M ->
  [0]^^n *> R <> blocks M *> qz c' j' n' R'.
Proof.
  intros Hc M n R Hn HM E. assert (Hc2 := offset_ge2 c' Hc).
  replace n with (4 + (n - 4)) in E by lia. rewrite lpow_add, Str_app_assoc in E. cbn [lpow app Str_app] in E.
  destruct (c' + 3 * j') as [| q] eqn:Eq; [lia |].
  destruct M as [| [| x] M].
  - cbn [blocks Str_app] in E. unfold qz in E. rewrite Eq in E. cbn [lpow app Str_app] in E.
    destruct (cons_inj _ _ _ _ E) as [_ E1]. discriminate (proj1 (cons_inj _ _ _ _ E1)).
  - rewrite blocks_cons in E. cbn [lpow app Str_app Nat.mul] in E. destruct (cons_inj _ _ _ _ E) as [_ E1].
    destruct M as [| [| y] M].
    + cbn [blocks Str_app] in E1. unfold qz in E1. rewrite Eq in E1. cbn [lpow app Str_app] in E1.
      destruct (cons_inj _ _ _ _ E1) as [_ E2]. discriminate (proj1 (cons_inj _ _ _ _ E2)).
    + rewrite blocks_cons in E1. cbn [lpow app Str_app Nat.mul] in E1. destruct (cons_inj _ _ _ _ E1) as [_ E2].
      destruct M as [| [| z] M].
      * cbn [blocks Str_app] in E2. unfold qz in E2. rewrite Eq in E2. cbn [lpow app Str_app] in E2.
        destruct (cons_inj _ _ _ _ E2) as [_ E3]. discriminate (proj1 (cons_inj _ _ _ _ E3)).
      * exact HM.
      * rewrite blocks_cons in E2. replace (3 * S z) with (S (3 * z + 2)) in E2 by lia.
        cbn [lpow app Str_app] in E2. destruct (cons_inj _ _ _ _ E2) as [_ E3].
        discriminate (proj1 (cons_inj _ _ _ _ E3)).
    + rewrite blocks_cons in E1. replace (3 * S y) with (S (3 * y + 2)) in E1 by lia.
      cbn [lpow app Str_app] in E1. destruct (cons_inj _ _ _ _ E1) as [_ E2].
      discriminate (proj1 (cons_inj _ _ _ _ E2)).
  - rewrite blocks_cons in E. replace (3 * S x) with (S (3 * x + 2)) in E by lia.
    cbn [lpow app Str_app] in E. destruct (cons_inj _ _ _ _ E) as [_ E1].
    discriminate (proj1 (cons_inj _ _ _ _ E1)).
Qed.

(* Quatre zeros puis n'importe quoi ne se lisent pas non plus comme des blocs (sans trois blocs vides de suite, ne
   finissant pas par un bloc vide, au moins un bloc) puis des zeros : la lecture a queue vide. *)
Lemma zeros4_pas_blocs_rem M n R n' R' : 4 <= n -> sans3z M -> M <> [] -> fin_nz M ->
  [0]^^n *> R <> blocks M *> [0]^^n' *> R'.
Proof.
  intros Hn HM Hnil Hfin E.
  replace n with (4 + (n - 4)) in E by lia. rewrite lpow_add, Str_app_assoc in E. cbn [lpow app Str_app] in E.
  destruct M as [| [| x] M]; [exact (Hnil eq_refl) | |].
  - rewrite blocks_cons in E. cbn [lpow app Str_app Nat.mul] in E. destruct (cons_inj _ _ _ _ E) as [_ E1].
    destruct M as [| [| y] M].
    + exact (Hfin [] eq_refl).
    + rewrite blocks_cons in E1. cbn [lpow app Str_app Nat.mul] in E1. destruct (cons_inj _ _ _ _ E1) as [_ E2].
      destruct M as [| [| z] M].
      * exact (Hfin [O] eq_refl).
      * exact HM.
      * rewrite blocks_cons in E2. replace (3 * S z) with (S (3 * z + 2)) in E2 by lia.
        cbn [lpow app Str_app] in E2. destruct (cons_inj _ _ _ _ E2) as [_ E3].
        discriminate (proj1 (cons_inj _ _ _ _ E3)).
    + rewrite blocks_cons in E1. replace (3 * S y) with (S (3 * y + 2)) in E1 by lia.
      cbn [lpow app Str_app] in E1. destruct (cons_inj _ _ _ _ E1) as [_ E2].
      discriminate (proj1 (cons_inj _ _ _ _ E2)).
  - rewrite blocks_cons in E. replace (3 * S x) with (S (3 * x + 2)) in E by lia.
    cbn [lpow app Str_app] in E. destruct (cons_inj _ _ _ _ E) as [_ E1].
    discriminate (proj1 (cons_inj _ _ _ _ E1)).
Qed.

Lemma blocks_zero_shape L (y : side) : exists r, blocks L *> 0 >> y = 0 >> r.
Proof.
  destruct L as [| x L]; [exists y; reflexivity |].
  exists ([1]^^(3 * x) *> blocks L *> 0 >> y). rewrite blocks_cons. reflexivity.
Qed.

(* Deux lectures du meme ruban droit (la seconde de forme quelconque, pourvu qu'elle commence par un zero apres ses
   blocs) : la plus courte des deux listes est un prefixe de l'autre (les blocs se lisent un par un), et la suite est
   determinee. *)
Lemma droite_prefixe_gen c j n R (y : side) : forall L L',
  blocks L *> qz c j n R = blocks L' *> 0 >> y -> length L <= length L' ->
  exists M, L' = L ++ M /\ qz c j n R = blocks M *> 0 >> y.
Proof.
  induction L as [| x L IH]; intros L' E HL.
  - exists L'. split; [reflexivity |]. cbn [blocks Str_app] in E. exact E.
  - destruct L' as [| x' L']; [cbn in HL; lia |].
    rewrite blocks_cons, blocks_cons in E. cbn [Str_app] in E.
    destruct (cons_inj _ _ _ _ E) as [_ E1].
    destruct (droite_zero c L j n R) as [r Er]. destruct (blocks_zero_shape L' y) as [r' Er'].
    unfold droite in Er. rewrite Er, Er' in E1.
    destruct (uns_zero_inj _ _ _ _ E1) as [Ex E2]. assert (x = x') by lia. subst x'.
    assert (E3 : blocks L *> qz c j n R = blocks L' *> 0 >> y) by (rewrite Er, Er', E2; reflexivity).
    destruct (IH L' E3 ltac:(cbn in HL; lia)) as [M [EM EQ]].
    exists M. split; [rewrite EM; reflexivity | exact EQ].
Qed.

Lemma droite_prefixe c c' j j' n n' R R' : forall L L',
  droite c L j n R = droite c' L' j' n' R' -> length L <= length L' ->
  exists M, L' = L ++ M /\ qz c j n R = blocks M *> qz c' j' n' R'.
Proof.
  intros L L' E HL. unfold droite in E.
  assert (Eq : qz c' j' n' R' = 0 >> ([1]^^(c' + 3 * j') *> [0]^^n' *> R')) by reflexivity.
  rewrite Eq in E |- *. exact (droite_prefixe_gen c j n R _ L L' E HL).
Qed.

(* Le theoreme central : une lecture a n >= 4 zeros est la lecture longue. *)
Theorem longue_4 W c L j n R : offset c -> sans3z L -> 4 <= n -> LectureLongue W c L j n R.
Proof.
  intros Hc HL Hn. split; [exact Hc |]. split; [exact HL |]. split.
  - intros c' L' j' n' R' Hc' HL' E.
    destruct (Nat.le_gt_cases (length L') (length L)) as [Hle | Hlt]; [exact Hle | exfalso].
    destruct (retour_g_inj _ _ _ _ _ _ _ _ _ _ _ _ E) as [_ Ed].
    destruct (droite_prefixe c c' j j' n n' R R' L L' Ed ltac:(lia)) as [M [EM EQ]].
    destruct M as [| m M]; [rewrite EM, app_nil_r in Hlt; lia |].
    unfold qz in EQ at 1. rewrite blocks_cons in EQ. cbn [Str_app] in EQ. destruct (cons_inj _ _ _ _ EQ) as [_ EQ1].
    destruct (droite_zero c' M j' n' R') as [r Er]. unfold droite in Er. rewrite Er in EQ1.
    replace n with (S (n - 1)) in EQ1 by lia. cbn [lpow app Str_app] in EQ1.
    destruct (uns_zero_inj _ _ _ _ EQ1) as [_ EQ2].
    rewrite EM in HL'. apply sans3z_app_r in HL'. apply sans3z_cons in HL'.
    apply (zeros4_pas_blocs c' j' n' R' Hc' M n R Hn HL').
    rewrite Er, <- EQ2. replace n with (S (n - 1)) at 1 by lia. cbn [lpow app Str_app]. reflexivity.
  - intros L' n' R' HL' Hfin Hn' E.
    destruct (Nat.le_gt_cases (length L') (length L + 1)) as [Hle | Hlt]; [exact Hle | exfalso].
    destruct (conf_inj _ _ _ _ E) as [_ E2]. apply str_app_inj in E2.
    replace n' with (S (n' - 1)) in E2 by lia. cbn [lpow app Str_app] in E2.
    destruct (droite_prefixe_gen c j n R _ L L' E2 ltac:(lia)) as [M [EM EQ]].
    destruct M as [| m M]; [rewrite EM, app_nil_r in Hlt; lia |].
    unfold qz in EQ. rewrite blocks_cons in EQ. cbn [Str_app] in EQ. destruct (cons_inj _ _ _ _ EQ) as [_ EQ1].
    destruct (blocks_zero_shape M ([0]^^(n' - 1) *> R')) as [r Er]. rewrite Er in EQ1.
    replace n with (S (n - 1)) in EQ1 by lia. cbn [lpow app Str_app] in EQ1.
    destruct (uns_zero_inj _ _ _ _ EQ1) as [_ EQ2].
    assert (HM : sans3z M) by (rewrite EM in HL'; apply sans3z_app_r in HL'; exact (sans3z_cons _ _ HL')).
    assert (Hnil : M <> []) by (intros EN; rewrite EM, EN, length_app in Hlt; cbn in Hlt; lia).
    assert (HfinM : fin_nz M).
    { intros P EP. apply (Hfin (L ++ m :: P)). rewrite EM, EP, <- app_assoc. reflexivity. }
    apply (zeros4_pas_blocs_rem M n R (S (n' - 1)) R' Hn HM Hnil HfinM).
    cbn [lpow app Str_app]. rewrite Er, <- EQ2. replace n with (S (n - 1)) at 1 by lia. cbn [lpow app Str_app]. reflexivity.
Qed.

(* La lecture longue est unique : deux lectures longues du meme ruban ont la meme liste et la meme queue. *)
Theorem longue_unique W c L j n R c' L' j' n' R' : LectureLongue W c L j n R -> LectureLongue W c' L' j' n' R' ->
  1 <= n -> 1 <= n' -> retour_g W c L j n R = retour_g W c' L' j' n' R' ->
  L = L' /\ c + 3 * j = c' + 3 * j' /\ [0]^^n *> R = [0]^^n' *> R'.
Proof.
  intros [Hc [HL [H1 _]]] [Hc' [HL' [H2 _]]] Hn Hn' E.
  assert (Hlen : length L = length L').
  { assert (A := H1 c' L' j' n' R' Hc' HL' E). assert (B := H2 c L j n R Hc HL (eq_sym E)). lia. }
  destruct (retour_g_inj _ _ _ _ _ _ _ _ _ _ _ _ E) as [_ Ed].
  destruct (droite_prefixe c c' j j' n n' R R' L L' Ed ltac:(lia)) as [M [EM EQ]].
  destruct M as [| m M]; [| rewrite EM, length_app in Hlen; cbn in Hlen; lia].
  rewrite app_nil_r in EM. subst L'. split; [reflexivity |].
  unfold qz in EQ. cbn [blocks Str_app] in EQ. destruct (cons_inj _ _ _ _ EQ) as [_ EQ1].
  replace n with (S (n - 1)) in EQ1 by lia. replace n' with (S (n' - 1)) in EQ1 by lia.
  cbn [lpow app Str_app] in EQ1. destruct (uns_zero_inj _ _ _ _ EQ1) as [E1 E2].
  split; [exact E1 |]. replace n with (S (n - 1)) by lia. replace n' with (S (n' - 1)) by lia.
  cbn [lpow app Str_app]. rewrite E2. reflexivity.
Qed.

(* Les decalages de deux lectures longues coincident (c determine par c + 3j modulo 3). *)
Lemma offset_eq c j c' j' : offset c -> offset c' -> c + 3 * j = c' + 3 * j' -> c = c' /\ j = j'.
Proof. intros [E | [E | E]] [E' | [E' | E']]; subst; lia. Qed.

(* Reciproque : une lecture a g <= 2 zeros, decalage 6, dont le reste commence par un zero puis se lit en blocs et une
   queue, n'est pas longue : la liste  L ++ (j + 2) :: 0^g ++ M'  est une lecture plus longue du meme ruban. C'est la
   relecture de LoiZeros2 (g + 1 zeros vus, dont le dernier est le zero de tete du bloc ou de la queue qui suit). *)
Lemma relecture_generale W L j g M' c' j' n' R' : g <= 2 ->
  retour_g W 6 L j g (blocks M' *> qz c' j' n' R') = retour_g W c' (L ++ (j + 2) :: [O]^^g ++ M') j' n' R'.
Proof.
  intros Hg. unfold retour_g at 2. rewrite blocks_app_r, blocks_cons, blocks_app_r.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia.
  destruct g as [| [| [| g]]]; try lia; unfold retour_g, qz; cbn [lpow blocks blk app Str_app]; reflexivity.
Qed.

Theorem courte_pas_longue W L j g M' c' j' n' R' : g <= 2 -> offset c' ->
  sans3z (L ++ (j + 2) :: [O]^^g ++ M') ->
  ~ LectureLongue W 6 L j g (blocks M' *> qz c' j' n' R').
Proof.
  intros Hg Hc' HS [_ [_ [H _]]].
  assert (A := H c' _ j' n' R' Hc' HS (relecture_generale W L j g M' c' j' n' R' Hg)).
  rewrite length_app in A. cbn in A. lia.
Qed.

(* La relecture a queue vide : le reste se lit en blocs (le dernier non vide) puis des zeros : la liste
   L ++ (j + 2) :: 0^g ++ M' est une lecture a queue vide plus longue de deux chiffres au moins. C'est la forme des
   21 lectures mortes courtes reelles qui ne se prolongent pas en compteur a queue (seance 17 : [0; 1; 2; 2] T0 c = 6,
   un zero, puis 111 puis 30 zeros : la vraie lecture est la remontee [0; 1; 2; 2; 2; 1] a 30 zeros). *)
Lemma relecture_generale_rem W L j g M' n' R' : g <= 2 ->
  retour_g W 6 L j g (blocks M' *> [0]^^n' *> R') = remontee_g W (L ++ (j + 2) :: [O]^^g ++ M') n' R'.
Proof.
  intros Hg. unfold remontee_g. rewrite blocks_app_r, blocks_cons, blocks_app_r.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia.
  destruct g as [| [| [| g]]]; try lia; unfold retour_g, qz; cbn [lpow blocks blk app Str_app]; reflexivity.
Qed.

Theorem courte_pas_longue_rem W L j g M' n' R' : g <= 2 -> 1 <= n' -> M' <> [] ->
  sans3z (L ++ (j + 2) :: [O]^^g ++ M') -> fin_nz (L ++ (j + 2) :: [O]^^g ++ M') ->
  ~ LectureLongue W 6 L j g (blocks M' *> [0]^^n' *> R').
Proof.
  intros Hg Hn' Hnil HS Hfin [_ [_ [_ H]]].
  assert (A := H _ n' R' HS Hfin Hn' (relecture_generale_rem W L j g M' n' R' Hg)).
  rewrite length_app in A. cbn in A. rewrite length_app, lpow_length in A. cbn in A.
  destruct M' as [| m M']; [exact (Hnil eq_refl) | cbn in A; lia].
Qed.

(* Un zero de plus dans n ou en tete de R : la meme configuration. *)
Lemma retour_g_S W c L j n R : retour_g W c L j (S n) R = retour_g W c L j n (0 >> R).
Proof.
  unfold retour_g, qz. change (0 >> R) with ([0]^^1 *> R). rewrite zeros_add.
  replace (n + 1) with (S n) by lia. reflexivity.
Qed.

Lemma LectureLongue_S W c L j n R : LectureLongue W c L j (S n) R <-> LectureLongue W c L j n (0 >> R).
Proof. unfold LectureLongue. rewrite retour_g_S. reflexivity. Qed.

(* Les lectures courtes de LoiZeros2 (1 <= g <= 3 zeros puis une queue 1^(c'+3j') puis des zeros) ne sont pas longues. *)
Corollary courte_queue_pas_longue W L j g c' j' n' R' : 1 <= g -> g <= 3 -> offset c' -> sans3z L ->
  ~ LectureLongue W 6 L j g ([1]^^(c' + 3 * j') *> [0]^^n' *> R').
Proof.
  intros H1 H3 Hc' HL. replace g with (S (g - 1)) by lia. rewrite LectureLongue_S.
  change (0 >> [1]^^(c' + 3 * j') *> [0]^^n' *> R') with (blocks [] *> qz c' j' n' R').
  apply (courte_pas_longue W L j (g - 1) [] c' j' n' R' ltac:(lia) Hc').
  rewrite app_nil_r. apply sans3z_app_fin; [exact HL | lia | lia].
Qed.

(* ---------- 4. L'invariant et ses fleches ne connaissent que la lecture longue ---------- *)

(* Un compteur de l'invariant a marque 1 (retour_k W 1 = retour_g W) est lu par sa lecture longue. *)
Theorem InvCompteur_longue conf : InvCompteur conf ->
  exists W k cc L j n R, conf = retour_k W (S k) cc L j n R /\ (k = O -> LectureLongue W cc L j n R).
Proof.
  intros [W [k [cc [L [j [n [R [E [_ [Hc [HL [Hn _]]]]]]]]]]]].
  exists W. exists k. exists cc. exists L. exists j. exists n. exists R. split; [exact E |]. intros _.
  apply longue_4; [exact Hc | exact (PS0_sans3z L HL) | exact Hn].
Qed.

(* Un passage ordinaire (DefsK.passage_k_1) depuis un retour a n >= 4 : le retour rendu est la lecture longue des qu'il
   garde quatre zeros ; sinon c'est une collision en cours (Assemblage.Collision, g <= 3), relue par relecture_longue. *)
Theorem passage_longue W c (Hc : offset c) L j L' j' n R : pas L j L' j' -> 4 <= n -> sans3z L' ->
  exists k', k' <= 4 /\ retour_g W c L j n R -->+ retour_g (W <* [1;1;1]) c L' j' (n - k') R /\
    (4 <= n - k' -> LectureLongue (W <* [1;1;1]) c L' j' (n - k') R).
Proof.
  intros Hp Hn HL'. destruct (passage_k_1 W c Hc L j L' j' n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. split; [exact H |]. intros H4. apply longue_4; assumption.
Qed.

Theorem passage_k_longue W c (Hc : offset c) m L j L' j' n R : pas L j L' j' -> 4 <= n -> sans3z L' ->
  exists k', k' <= 4 /\ retour_k W (S m) c L j n R -->+ retour_g (mur_k m W) c L' j' (n - k') R /\
    (4 <= n - k' -> LectureLongue (mur_k m W) c L' j' (n - k') R).
Proof.
  intros Hp Hn HL'. destruct (passage_k W c Hc m L j L' j' n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. split; [exact H |]. intros H4. apply longue_4; assumption.
Qed.

(* Une chaine comptee (LoiZerosBudget.chaineAC_g) : la fin de chaine est la lecture longue. *)
Theorem chaineAC_longue c (Hc : offset c) p a L0 j0 L j : chaineAC p a L0 j0 L j -> sans3z L ->
  forall W n R, 4 * a + 4 <= n ->
  retour_g W c L0 j0 n R -->* retour_g (W <* [1]^^(3 * p)) c L j (n - 4 * a) R /\
  LectureLongue (W <* [1]^^(3 * p)) c L j (n - 4 * a) R.
Proof.
  intros Hch HL W n R Hn. split; [apply (chaineAC_g c Hc p a L0 j0 L j Hch W n R); lia |].
  apply longue_4; [exact Hc | exact HL | lia].
Qed.

(* La jonction (Jonction.jonction) : le compteur ne est la lecture longue des qu'il garde quatre zeros. *)
Theorem jonction_longue B Ls Ls' j' n r : vide Ls Ls' j' -> 4 <= n -> sans3z Ls' ->
  exists k, k <= 4 /\ B {{A}}> [0;1;1;1;1] *> blocks Ls *> [0]^^n *> r -->+ retour_g (B <* [1;1;1]) 6 Ls' j' (n - k) r /\
    (4 <= n - k -> LectureLongue (B <* [1;1;1]) 6 Ls' j' (n - k) r).
Proof.
  intros Hv Hn HL. destruct (jonction B Ls Ls' j' n r Hv Hn) as [k [Hk H]].
  exists k. split; [exact Hk |]. split; [exact H |]. intros H4. apply longue_4; [left; reflexivity | exact HL | exact H4].
Qed.

(* Phi (Phi.phi, Phi.phi1) : les deux retours fixes sont la lecture longue des que n >= 4. *)
Theorem phi_longue n r : 4 <= n ->
  LectureLongue (const 0 <* [1]^^165) 7 [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2] 6 n r.
Proof. intros Hn. apply longue_4; [right; left; reflexivity | exact I | exact Hn]. Qed.

Theorem phi1_longue n r : 4 <= n -> LectureLongue Wphi 2 [1%nat; 4; O] O n r.
Proof. intros Hn. apply longue_4; [right; right; reflexivity | exact I | exact Hn]. Qed.

(* Une collision relue (LoiZeros2.relecture_g1 a g3, Collision6) : la relecture est la lecture longue des que la
   nouvelle queue a quatre zeros devant elle. *)
Theorem relecture_longue W L j g c' j' n' R' : 1 <= g -> g <= 3 -> offset c' -> 4 <= n' ->
  sans3z (L ++ (j + 2) :: [O]^^(g - 1)) ->
  retour_g W 6 L j g ([1]^^(c' + 3 * j') *> [0]^^n' *> R') = retour_g W c' (L ++ (j + 2) :: [O]^^(g - 1)) j' n' R' /\
  LectureLongue W c' (L ++ (j + 2) :: [O]^^(g - 1)) j' n' R'.
Proof.
  intros H1 H3 Hc' Hn' HS. split.
  - replace g with (S (g - 1)) at 1 by lia. rewrite retour_g_S.
    change (0 >> [1]^^(c' + 3 * j') *> [0]^^n' *> R') with (blocks [] *> qz c' j' n' R').
    rewrite (relecture_generale W L j (g - 1) [] c' j' n' R' ltac:(lia)). rewrite app_nil_r. reflexivity.
  - apply longue_4; assumption.
Qed.

(* ---------- 5. La loi des zeros sur la lecture longue ---------- *)
Definition LoiZeros3 : Prop :=
  forall W c L j n R, c0 -->* retour_g W c L j n R -> LectureLongue W c L j n R -> mort1 L ->
  exists R', [0]^^n *> R = [0]^^8 *> R'.

(* Elle donne LoiZeros2 sur les listes PS0 a decalage offset : exactement ce que l'invariant fournit. *)
Theorem LoiZeros3_LoiZeros2_ps0 : LoiZeros3 -> forall W c L j n R, c0 -->* retour_g W c L j n R ->
  offset c -> PS0 L -> mort1 L -> 4 <= n -> exists R', [0]^^n *> R = [0]^^8 *> R'.
Proof.
  intros HL W c L j n R Hr Hc HP Hm Hn. apply (HL W c L j n R Hr); [| exact Hm].
  apply longue_4; [exact Hc | exact (PS0_sans3z L HP) | exact Hn].
Qed.

(* Plus faible que LoiZeros2 sur une seule chose : LoiZeros2 parle aussi des lectures a n >= 4 de listes hors PS0 ou de
   decalage quelconque, que l'invariant ne produit jamais. Reciproquement, LoiZeros2 n'implique pas LoiZeros3 : la loi
   sur la lecture longue parle aussi des lectures a moins de quatre zeros qui ne se prolongent pas (mesure : aucune). *)
Theorem LoiZeros3_retour8 : LoiZeros3 -> forall W c L j n R, c0 -->* retour_g W c L j n R ->
  offset c -> PS0 L -> mort1 L -> 4 <= n -> exists R', retour_g W c L j n R = retour_g W c L j 8 R'.
Proof.
  intros HL W c L j n R Hr Hc HP Hm Hn.
  destruct (LoiZeros3_LoiZeros2_ps0 HL W c L j n R Hr Hc HP Hm Hn) as [R' E].
  exists R'. exact (retour_g_zeros W c L j n R 8 R' E).
Qed.

Corollary LoiZeros3_inv : LoiZeros3 -> forall W c L j n R, c0 -->* retour_g W c L j n R ->
  offset c -> PS0 L -> mort1 L -> 4 <= n ->
  exists R', [0]^^n *> R = [0]^^8 *> R' /\ retour_g W c L j n R = retour_g W c L j 8 R'.
Proof.
  intros HL W c L j n R Hr Hc HP Hm Hn.
  destruct (LoiZeros3_LoiZeros2_ps0 HL W c L j n R Hr Hc HP Hm Hn) as [R' E].
  exists R'. split; [exact E | exact (retour_g_zeros W c L j n R 8 R' E)].
Qed.

(* La mort par bloc vide sous la loi sur la lecture longue (LoiZeros.mort_bloc_vide_ctx8 avec n = 8). *)
Theorem mort_bloc_vide_loi3 : LoiZeros3 -> forall W c (Hc : offset c) y1 Y' j n R, headok Y' -> PS0 (O :: S y1 :: Y') ->
  Atteint8 1 c (O :: S y1 :: Y') j -> c0 -->* retour_g W c (O :: S y1 :: Y') j n R -> 4 <= n ->
  exists R', retour_g W c (O :: S y1 :: Y') j n R = retour_g W c (O :: S y1 :: Y') j 8 R' /\
    (CtxN8 0 R' -> exists r0, retour_g W c (O :: S y1 :: Y') j n R -->+ W <{{A}} [1;0;0] *> r0 /\ CtxN8 0 r0).
Proof.
  intros HL W c Hc y1 Y' j n R HY HP HA Hr Hn.
  assert (Hm : mort1 (O :: S y1 :: Y')) by (right; eexists; reflexivity).
  destruct (LoiZeros3_retour8 HL W c _ j n R Hr Hc HP Hm Hn) as [R' E].
  exists R'. split; [exact E |]. intros HC. rewrite E.
  assert (H8 : CtxN8 (8 - 8) R') by (replace (8 - 8) with O by lia; exact HC).
  exact (mort_bloc_vide_ctx8 W c Hc y1 Y' j 8 R' HY HA ltac:(lia) H8).
Qed.

(* ---------- 6. Naissance8b : les cas prouvables ---------- *)

(* Devant le ruban vide, la loi est triviale : n zeros puis le ruban vide, c'est huit zeros puis le ruban vide. *)
Lemma loi_vide n : exists R', [0]^^n *> const 0 = [0]^^8 *> R'.
Proof. exists (const 0). rewrite zeros_const, zeros_const. reflexivity. Qed.

(* Un niveau entier sur le ruban vide : la chaine avance quel que soit son nombre de passages A (le ruban vide fournit
   tous les zeros), et chaque retour satisfait la loi. Les 14 morts d'origine « regles » dont le ruban est vide apres
   la queue (RESULTATS-16, section 2) sont de cette forme. *)
Theorem niveau_vide W c (Hc : offset c) p a L0 j0 L j n : chaineAC p a L0 j0 L j ->
  retour_g W c L0 j0 n (const 0) -->* retour_g (W <* [1]^^(3 * p)) c L j n (const 0) /\
  exists R', [0]^^n *> const 0 = [0]^^8 *> R'.
Proof.
  intros Hch. split; [| apply loi_vide].
  rewrite (retour_g_const_any W c L0 j0 n), <- (retour_g_const_any W c L0 j0 (n + 4 * a)).
  rewrite (retour_g_const_any _ c L j n), <- (retour_g_const_any _ c L j (n + 4 * a - 4 * a)).
  apply (chaineAC_g c Hc p a L0 j0 L j Hch W (n + 4 * a) (const 0)). lia.
Qed.

(* Budget par le nombre de passages : a <= p (chaineAC_a_p), donc n0 >= 8 + 4p suffit. Le nombre de passages p se lit
   sur le mur (il grandit de 3p), alors que a demande de connaitre chaque regle. Pour la mort du passage 3 (RESULTATS-16) :
   p = 215 514 passages, n0 = 14 318 782 >= 8 + 4p. *)
Theorem loi_zeros_niveau_p W c (Hc : offset c) p a L0 j0 L j n0 R : chaineAC p a L0 j0 L j -> 8 + 4 * p <= n0 ->
  retour_g W c L0 j0 n0 R -->* retour_g (W <* [1]^^(3 * p)) c L j (n0 - 4 * a) R /\
  exists R', [0]^^(n0 - 4 * a) *> R = [0]^^8 *> R'.
Proof.
  intros Hch Hn. assert (Ha := chaineAC_a_p p a L0 j0 L j Hch).
  apply (loi_zeros_niveau W c Hc p a L0 j0 L j n0 R Hch). lia.
Qed.

(* Le second depart fixe de Phi avec obstacle : [2; 0; 1; 1] T0 c = 6 (20 niveaux morts sur 122, a = 1 mesure). Un seul
   passage : regle B (bloc vide apres le 2, X = [1; 1] devient [2; 1]) puis regle A sur [2; 1] : liste [0; 1; 2; 1; 0] T0,
   morte (bloc vide en tete). *)
Lemma pasA_2011 : pasA [2; O; 1%nat; 1%nat] O [O; 1%nat; 2; 1%nat; O] O.
Proof.
  change [2; O; 1%nat; 1%nat] with ([] ++ S (S O) :: O :: [1%nat; 1%nat]).
  change [O; 1%nat; 2; 1%nat; O] with ([] ++ O :: 1%nat :: [2; 1%nat; O]).
  apply pasA_B; [constructor |]. cbn [bump fst snd]. change [2; 1%nat; O] with ([2; 1%nat] ++ [O]).
  apply pasA_A. repeat constructor.
Qed.

Lemma chaineAC_2011 : chaineAC 1 1 [2; O; 1%nat; 1%nat] O [O; 1%nat; 2; 1%nat; O] O.
Proof. exact (cAC_A 0 0 _ _ _ _ _ _ pasA_2011 (cAC_0 _ _)). Qed.

(* Ne avec n0 >= 12 zeros, ce niveau meurt en [0; 1; 2; 1; 0] T0 avec n0 - 4 >= 8 zeros : la conclusion de LoiZeros3 pour
   cette mort (la lecture rendue est longue des que n0 - 4 >= 4). Mesure : n0 >= 40 sur les 20 cas. *)
Theorem figee_2011_loi W n0 R : 12 <= n0 ->
  retour_g W 6 [2; O; 1%nat; 1%nat] O n0 R -->* retour_g (W <* [1]^^3) 6 [O; 1%nat; 2; 1%nat; O] O (n0 - 4) R /\
  LectureLongue (W <* [1]^^3) 6 [O; 1%nat; 2; 1%nat; O] O (n0 - 4) R /\
  exists R', [0]^^(n0 - 4) *> R = [0]^^8 *> R'.
Proof.
  intros Hn. assert (H := loi_zeros_niveau W 6 (or_introl eq_refl) 1 1 _ _ _ _ n0 R chaineAC_2011 ltac:(lia)).
  replace (n0 - 4 * 1) with (n0 - 4) in H by lia. replace (3 * 1) with 3 in H by lia.
  destruct H as [H1 H2]. split; [exact H1 |]. split; [| exact H2].
  apply longue_4; [left; reflexivity | exact I | lia].
Qed.

(* La famille figee8 ([2; 0] c = 2, LoiZeros2.figee8_loi2) rend elle aussi la lecture longue. *)
Theorem figee8_longue W n0 R : 12 <= n0 -> LectureLongue (W <* [1]^^3) 2 [O; 1%nat; 1%nat] O (n0 - 4) R.
Proof. intros Hn. apply longue_4; [right; right; reflexivity | exact I | lia]. Qed.
