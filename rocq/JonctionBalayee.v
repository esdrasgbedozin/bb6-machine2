(* Machine 2 : la jonction du fond pour les formes balayees  N 0 1 S'  (etape 4).

   Les listes gelees sous le mur sont des formes balayees (balayage_B) : un bloc vide gele est un 0 suivi
   d'un 1, precede d'un prefixe sans bloc vide N, et suivi d'une sous-liste S' sans bloc vide dont le
   premier chiffre vaut au moins 2 (ou S' vide). Ce fichier traite le dernier chiffre 1 (les autres sont
   deja couverts par [gelee]) :
   - N = [] : bloc vide en tete, replongee ([fond_tete_vide]) ;
   - N = N' ++ [a+2] : regle B au fond ([vide_B] puis [vide_C]), resultat N' a 1 2 S1 avec la queue T a'
     (moule, queue T1, ou bloc vide en tete selon a et a') ;
   - N = [1] : forme E1 au fond ([E1_v], nouvelle brique : E1 ne lit que les deux premieres cases de S'),
     puis E2 a queue vide ([E2_v], E2 avec la relation [vide] au lieu de [pas]) ;
   - N = N'' ++ [x; 1] : regle C1 au fond ([fond_C1], nouvelle brique : aucun zero lu), la liste
     redevient sans bloc vide et [jonction_totale_nz] conclut.
   Non couvert ici : S' = [] avec a = 0 (liste N' ++ [2; 0; 1] : le premier passage donne N' 0 1 0 avec
   T0, hors du moule ; chaine decrite dans README.md). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 Plongee Niveau Fond Jonction JonctionMoule.

(* ---------- Outils ---------- *)

(* Une liste non vide de premier chiffre >= 1, suivie de n'importe quoi, commence par 0 1. *)
Lemma shape_any Ls X : headok Ls -> Ls <> [] -> exists r', blocks Ls *> X = [0;1] *> r'.
Proof.
  intros H Hne. destruct Ls as [|x Ls1]; [exfalso; apply Hne; reflexivity |].
  cbn in H. destruct x as [|b]; [lia |].
  rewrite blocks_S. replace (3 * b + 3) with (S (3 * b + 2)) by lia. cbn [lpow].
  exists ([1]^^(3 * b + 2) *> blocks Ls1 *> X). reflexivity.
Qed.

(* Premier chiffre >= 2. *)
Definition head2 (S : list nat) : Prop := match S with [] => False | d :: _ => 2 <= d end.

Lemma head2_nz_not1 S : head2 S -> S <> [1%nat].
Proof. intros H E. subst. cbn in H. lia. Qed.

(* ---------- Un retour au mur de liste sans bloc vide, queue quelconque ---------- *)

(* Moule (j <> 1, pas [1] T0), queue T1 ([jonction_T1]) ou [1] T0 ([liste_1_plongee]) : arrivee. *)
Lemma retour_nz W Z j n R : nz Z -> 12 <= n ->
  exists K, retour_g W 6 Z j n R -->* K /\ arrivee 4 n R K.
Proof.
  intros HZ Hn. destruct (Nat.eq_dec j 1) as [Ej | Ej].
  - subst j. destruct (jonction_T1 W Z n R HZ Hn) as [K [HK Ha]].
    exists K. split; [apply progress_evstep; exact HK | exact Ha].
  - destruct (list_eq_dec Nat.eq_dec Z [1%nat]) as [EZ | EZ].
    + destruct j as [|j].
      * subst Z. destruct (liste_1_plongee W n R ltac:(lia)) as [r' Hr].
        eexists. split; [apply progress_evstep; exact Hr |]. right. eexists. eexists. reflexivity.
      * eexists. split; [apply evstep_refl'; reflexivity |].
        left. exists W, Z, (S j), O. split; [lia | split; [f_equal; lia |]].
        apply Moule_nz; [exact HZ | lia | intros [_ E]; discriminate].
    + eexists. split; [apply evstep_refl'; reflexivity |].
      left. exists W, Z, j, O. split; [lia | split; [f_equal; lia |]].
      apply Moule_nz; [exact HZ | exact Ej | intros [E _]; exact (EZ E)].
Qed.

(* Un resultat brut (SM0) avec les conditions de tete, queue quelconque : arrivee. *)
Lemma retour_sm0 W Z j n R : SM0 j Z -> TopOk Z j -> 12 + 4 * length Z <= n ->
  exists K, retour_g W 6 Z j n R -->* K /\ arrivee (4 + 4 * length Z) n R K.
Proof.
  intros HS HT Hn. destruct (Nat.eq_dec j 1) as [Ej | Ej].
  - subst j. destruct (sm0_moule1 Z HS HT) as [HM | [Y EY]].
    + destruct (jonction_T1_sm Z W n R HM Hn) as [K [HK Ha]].
      exists K. split; [apply progress_evstep; exact HK | exact Ha].
    + subst Z.
      destruct (fin_niveau_bloc_vide_g W 6 ltac:(left; reflexivity) Y 1%nat n R (SM0_zero_headok _ Y HS)) as [R' [_ Hr]].
      eexists. split; [apply progress_evstep; exact Hr |]. right. exists W. eexists. reflexivity.
  - destruct (suite_retour_g W 6 ltac:(left; reflexivity) Z j n R HS Ej HT) as [HM | [r' Hr]].
    + eexists. split; [apply evstep_refl'; reflexivity |].
      left. exists W, Z, j, O. split; [lia | split; [f_equal; lia | exact HM]].
    + eexists. split; [apply progress_evstep; exact Hr |]. right. exists W. eexists. reflexivity.
Qed.

(* ---------- E1 au fond : contexte droit quelconque ---------- *)

(* E1 ne lit que la marque, les trois blocs 1 0 1 et les deux premieres cases du bloc suivant. *)
Theorem E1_v B b Z X :
  B {{A}}> [0;1;1;1;1] *> blocks (1%nat :: O :: 1%nat :: S b :: Z) *> X -->+
  B <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks (S b :: Z) *> X.
Proof.
  rewrite blocks_cons, blocks_cons, blocks_cons, blocks_S. replace (3 * b + 3) with (S (3 * b + 2)) by lia.
  cbn [lpow]. execute.
Qed.

(* ---------- E2 a queue vide : la marque 3 puis le premier passage decrit par [vide] ---------- *)

Theorem E2_v W Z X' j' n r : vide Z X' j' -> 4 <= n ->
  exists k, k <= 4 /\
  W {{A}}> [0] *> [1]^^10 *> blocks Z *> [0]^^n *> r -->+ retour_g (mur3 W) 6 X' j' (n - k) r.
Proof.
  intros Hv Hn. destruct (vide_core Z X' j' Hv n r Hn) as [k [Hk Hc]].
  exists k. split; [exact Hk |].
  assert (Hne : Z <> []) by (intros E; subst; inversion Hv; destruct P; discriminate).
  destruct (shape_any Z ([0]^^n *> r) (vide_headok _ _ _ Hv) Hne) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply marker3P |]. rewrite <- E.
  fol (Hc (W <* [1] <* [0;1;1]^^3)). rewrite mur3_eq. unfold retour_g. fin.
Qed.

(* ---------- Regle C1 au fond : aucun zero lu, la liste reste a queue vide ---------- *)

Theorem fond_C1 B P a b Y n r : nz P ->
  B {{A}}> [0;1;1;1;1] *> blocks (P ++ S a :: 1%nat :: O :: S b :: Y) *> [0]^^n *> r -->+
  B <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (P ++ (S a + 1 + S b) :: Y) *> [0]^^n *> r.
Proof.
  intros HP.
  destruct (shape_any (P ++ S a :: 1%nat :: O :: S b :: Y) ([0]^^n *> r)
              (nz_app_headok P (S a) _ HP ltac:(lia)) ltac:(destruct P; discriminate)) as [r' E].
  rewrite E. eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (B <* [0;0;1;1;1]) with (B <* [0;1;1;1] <* [0]) by reflexivity.
  rewrite blocks_app_r, !blocks_cons.
  fol (sweepC (B <* [0;1;1;1]) P HP a (3 * S b)).
  rewrite blocks_app_r, blocks_cons.
  replace (3 * a + 6 + 3 * S b) with (3 * (S a + 1 + S b)) by lia. fin.
Qed.

(* ---------- La jonction pour les formes balayees  N 0 1 S'  de dernier chiffre 1 ---------- *)

(* S' non vide, premier chiffre >= 2, dernier chiffre 1. *)
Theorem jonction_balayee B N S0 n r : nz N -> nz S0 -> head2 (S0 ++ [1%nat]) ->
  16 + 4 * length (N ++ O :: 1%nat :: S0 ++ [1%nat]) <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks (N ++ O :: 1%nat :: S0 ++ [1%nat]) *> [0]^^n *> r -->* K /\
            arrivee (8 + 4 * length (N ++ O :: 1%nat :: S0 ++ [1%nat])) n r K.
Proof.
  intros HN HS Hh Hn.
  set (Ls := N ++ O :: 1%nat :: S0 ++ [1%nat]) in *.
  (* S0 est non vide (sinon S' = [1], tete 1) : S0 = S1 ++ [d + 1]. *)
  assert (HS0 : S0 <> []) by (intros E; subst S0; cbn in Hh; lia).
  destruct (exists_last HS0) as [S1 [d ES]]. subst S0. apply nz_last in HS as [HS1 Hd].
  destruct d as [|d]; [lia |].
  destruct N as [|x N1].
  - (* N = [] : bloc vide en tete, replongee dans B. *)
    subst Ls. cbn [app].
    replace ([0]^^n *> r) with (0 >> ([0]^^(n - 1) *> r))
      by (rewrite (zeros_split 1 n r); [reflexivity | lia]).
    destruct (fond_tete_vide B (1%nat :: (S1 ++ [S d]) ++ [1%nat]) ([0]^^(n - 1) *> r)) as [K [HK Hpl]].
    exists K. split; [apply progress_evstep; exact HK |]. right. exists B. exact Hpl.
  - destruct (exists_last (l := x :: N1) ltac:(discriminate)) as [N' [v EN]]. rewrite EN in *. subst Ls. rewrite EN in Hn |- *.
    apply nz_last in HN as [HN' Hv].
    destruct v as [|[|a]]; [lia | |].
    + (* N = N' ++ [1] : forme E1 ou regle C1 au fond. *)
      destruct N' as [|y N1'].
      * (* [1; 0; 1] ++ S' : E1 puis E2 a queue vide (vide_C sur S'). *)
        cbn [app].
        assert (Hvd : vide ((S1 ++ [S d]) ++ [1%nat]) S1 d) by (rewrite <- app_assoc; apply vide_C, HS1).
        destruct (S1 ++ [S d]) as [|s T] eqn:ES; [destruct S1; discriminate |].
        cbn in Hh. destruct s as [|s]; [lia |]. cbn [app] in Hvd |- *.
        destruct (E2_v (B <* [1;1;1]) (S s :: T ++ [1%nat]) S1 d n r Hvd ltac:(lia)) as [k [Hk H2]].
        destruct (retour_nz (mur3 (B <* [1;1;1])) S1 d (n - k) r HS1 ltac:(lia)) as [K [H3 Ha]].
        exists K. split.
        { apply progress_evstep. eapply progress_trans; [apply (E1_v B s (T ++ [1%nat])) |].
          eapply progress_evstep_trans; [exact H2 | exact H3]. }
        { apply (arrivee_mono (4 + k)); [lia |]. apply arrivee_shift. exact Ha. }
      * (* N'' ++ [y; 1; 0; 1] ++ S' : regle C1 au fond, puis liste sans bloc vide. *)
        apply nz_cons in HN' as [Hy HN1'].
        destruct y as [|y]; [lia |].
        destruct (exists_last (l := S y :: N1') ltac:(discriminate)) as [N'' [z EN']].
        rewrite EN'. rewrite <- !app_assoc. cbn [app].
        assert (Hnz : nz (S y :: N1')) by (apply nz_cons; split; [lia | exact HN1']).
        rewrite EN' in Hnz. apply nz_last in Hnz as [HN'' Hz]. destruct z as [|z]; [lia |].
        pose proof (fond_C1 B N'' z 0 (S1 ++ [S d; 1%nat]) n r HN'') as H1.
        destruct (jonction_totale_nz (B <* [1;1;1]) (N'' ++ (S z + 1 + 1) :: S1 ++ [S d; 1%nat]) n r) as [K [H2 Ha]].
        { apply nz_app. split; [exact HN'' |]. apply nz_cons. split; [lia |].
          apply nz_app. split; [exact HS1 |]. apply nz_cons. split; [lia |]. apply nz_cons. split; [lia | constructor]. }
        { destruct N''; discriminate. }
        { lia. }
        exists K. split; [apply progress_evstep; eapply progress_evstep_trans; [exact H1 | exact H2] |].
        apply (arrivee_mono 8); [lia | exact Ha].
    + (* N = N' ++ [a + 2] : regle B au fond, sous-liste 2 S1 (d+1) 1 par la regle C. *)
      assert (Hvd : vide (N' ++ S (S a) :: O :: 1%nat :: (S1 ++ [S d]) ++ [1%nat]) (N' ++ a :: 1%nat :: 2 :: S1) d).
      { apply vide_B; [exact HN' |].
        replace (2 :: (S1 ++ [S d]) ++ [1%nat]) with ((2 :: S1) ++ [S d; 1%nat])
          by (cbn [app]; rewrite <- app_assoc; reflexivity).
        apply vide_C. apply nz_cons. split; [lia | exact HS1]. }
      rewrite <- !app_assoc in Hvd. cbn [app] in Hvd.
      rewrite <- !app_assoc. cbn [app].
      destruct (jonction B _ _ _ n r Hvd ltac:(lia)) as [k [Hk H1]].
      assert (HL1 : length ((N' ++ [S (S a)]) ++ O :: 1%nat :: (S1 ++ [S d]) ++ [1%nat]) = length N' + length S1 + 5)
        by (repeat first [rewrite length_app | progress cbn [length]]; lia).
      assert (HL1' : length (N' ++ S (S a) :: O :: 1%nat :: S1 ++ [S d; 1%nat]) = length N' + length S1 + 5)
        by (repeat first [rewrite length_app | progress cbn [length]]; lia).
      assert (HL2 : length (N' ++ O :: 1%nat :: 2 :: S1) = length N' + length S1 + 3)
        by (repeat first [rewrite length_app | progress cbn [length]]; lia).
      destruct a as [|a].
      * (* a = 0 : N' 0 1 2 S1 avec T d : resultat brut avec conditions de tete. *)
        destruct (retour_sm0 (B <* [1;1;1]) (N' ++ O :: 1%nat :: 2 :: S1) d (n - k) r) as [K [H2 Ha]].
        { exists N', (O :: 1%nat :: 2 :: S1). split; [exact HN' | split; [| reflexivity]].
          apply R_sub. apply SM_cons2; [lia |]. apply SM0_nz, HS1. }
        { split.
          - intros [E _]. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia.
          - intros E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
        { lia. }
        exists K. split; [apply progress_evstep; eapply progress_evstep_trans; [exact H1 | exact H2] |].
        apply (arrivee_mono (4 + 4 * length (N' ++ O :: 1%nat :: 2 :: S1) + k)); [lia |].
        apply arrivee_shift. exact Ha.
      * (* a >= 1 : liste sans bloc vide avec T d. *)
        destruct (retour_nz (B <* [1;1;1]) (N' ++ S a :: 1%nat :: 2 :: S1) d (n - k) r) as [K [H2 Ha]].
        { apply nz_app. split; [exact HN' |]. apply nz_cons. split; [lia |]. apply nz_cons. split; [lia |].
          apply nz_cons. split; [lia | exact HS1]. }
        { lia. }
        exists K. split; [apply progress_evstep; eapply progress_evstep_trans; [exact H1 | exact H2] |].
        apply (arrivee_mono (4 + k)); [lia |]. apply arrivee_shift. exact Ha.
Qed.

(* S' = [] : la liste  N' (a+3) 0 1 ; la regle B au fond donne  N' (a+1) 1 0  avec T0, dans le moule. *)
Theorem jonction_balayee_fin B N' a n r : nz N' ->
  16 + 4 * length (N' ++ [S (S (S a)); O; 1%nat]) <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks (N' ++ [S (S (S a)); O; 1%nat]) *> [0]^^n *> r -->* K /\
            arrivee (8 + 4 * length (N' ++ [S (S (S a)); O; 1%nat])) n r K.
Proof.
  intros HN Hn.
  assert (Hvd : vide (N' ++ [S (S (S a)); O; 1%nat]) (N' ++ [S a; 1%nat; O]) O).
  { change (N' ++ [S (S (S a)); O; 1%nat]) with (N' ++ S (S (S a)) :: O :: 1%nat :: []).
    change (N' ++ [S a; 1%nat; O]) with (N' ++ S a :: 1%nat :: [O]).
    apply vide_B; [exact HN |]. change [2] with ([] ++ [S (S O)]). apply vide_A.
    change [O] with ([] ++ [O]). apply pas_A. constructor. }
  destruct (jonction B _ _ _ n r Hvd ltac:(lia)) as [k [Hk H1]].
  assert (HL1 : length (N' ++ [S (S (S a)); O; 1%nat]) = length N' + 3) by (repeat first [rewrite length_app | progress cbn [length]]; lia).
  assert (HL2 : length (N' ++ [S a; 1%nat; O]) = length N' + 3) by (repeat first [rewrite length_app | progress cbn [length]]; lia).
  destruct (retour_sm0 (B <* [1;1;1]) (N' ++ [S a; 1%nat; O]) O (n - k) r) as [K [H2 Ha]].
  { exists (N' ++ [S a; 1%nat]), [O]. split.
    - apply nz_app. split; [exact HN |]. apply nz_cons. split; [lia |]. apply nz_cons. split; [lia | constructor].
    - split; [apply R_zero; reflexivity | rewrite <- app_assoc; reflexivity]. }
  { split.
    - intros [E _]. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia.
    - intros E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
  { lia. }
  exists K. split; [apply progress_evstep; eapply progress_evstep_trans; [exact H1 | exact H2] |].
  apply (arrivee_mono (4 + 4 * length (N' ++ [S a; 1%nat; O]) + k)); [lia |].
  apply arrivee_shift. exact Ha.
Qed.

(* ---------- Extension de [gelee] ---------- *)

(* Les formes balayees de dernier chiffre 1 couvertes ici. *)
Definition balayee1 (Ls : list nat) : Prop :=
  (exists N S0, nz N /\ nz S0 /\ head2 (S0 ++ [1%nat]) /\ Ls = N ++ O :: 1%nat :: S0 ++ [1%nat])
  \/ (exists N' a, nz N' /\ Ls = N' ++ [S (S (S a)); O; 1%nat]).

Definition gelee2 (Ls : list nat) : Prop := gelee Ls \/ balayee1 Ls.

Theorem jonction_totale_gelee2 B Ls n r : gelee2 Ls -> 16 + 4 * length Ls <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks Ls *> [0]^^n *> r -->* K /\ arrivee (8 + 4 * length Ls) n r K.
Proof.
  intros [Hg | [[N [S0 [HN [HS [Hh E]]]]] | [N' [a [HN E]]]]] Hn.
  - apply jonction_totale_moule; assumption.
  - subst Ls. apply jonction_balayee; assumption.
  - subst Ls. apply jonction_balayee_fin; assumption.
Qed.

Corollary fond_jonction_gelee2 Ls B n r : gelee2 Ls -> 16 + 4 * length Ls <= n ->
  exists K, debut_plongee (rstack Ls (B <* [0;0])) (S n) r -->+ K /\ arrivee (8 + 4 * length Ls) n r K.
Proof.
  intros Hg Hn. destruct (jonction_totale_gelee2 B Ls n r Hg Hn) as [K [HK Ha]].
  exists K. split; [| exact Ha]. eapply progress_evstep_trans; [apply fond_niveau | exact HK].
Qed.
