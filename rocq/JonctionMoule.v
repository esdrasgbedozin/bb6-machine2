(* Machine 2 : la jonction du fond pour les listes du moule avec blocs vides (etape 3).

   1. Forme gelee d'un bloc vide (traceur, puis [balayage_B]) : la liste n'est gelee sous le mur que
      dans sa forme balayee vers la droite (rstack). Or le balayage vers la droite ne laisse pas un
      bloc vide tel quel : sur  P (m+2) 0 b Y  il fait le demi-tour de la regle B (rsEnd, turn0) et
      repart sur la sous-liste (b+1) Y. La pile gauche au moment ou la tete atteint la queue est
      exactement  rstack (P m 1 (b+1) Y) : le chiffre gele 0 (un 1 isole) n'apparait que pour m = 0,
      et il est alors suivi d'un chiffre 1. [plongee_debris] et [fond_niveau] n'ont aucune hypothese
      sur la liste : le front traverse le 1 isole par [eat1] ([traversee_bloc] avec v = 0) et laisse
      un bloc vide. Verifie au traceur sur [2;0;1;3] -> [0;1;2;3], [3;2;0;1] -> [3;0;1;2],
      [1;2;0;2;1] -> [1;0;1;3;1], [2;0;2;0;1] -> [0;1;1;1;2].
   2. Au fond, une liste vide, ou qui commence par un bloc vide, replonge dans B en 19 pas
      ([tete_vide], [fond_tete_vide], [fond_liste_vide]) : les deux cases qui suivent la marque sont
      0 0, quel que soit ce qui vient apres (lemmes [bloc_vide_tete] et [bloc_vide_tete0]).
   3. Queue T1 pour toute sous-liste du moule ([sm_pas1], variante de [sm_pas] sans j <> 1 ; la regle
      C1 conserve T1 mais raccourcit la liste de deux chiffres) : [jonction_T1_sm] par recurrence
      forte sur la longueur.
   4. Totalite ([jonction_totale_moule], [fond_jonction_moule]) pour les listes gelees Ls suivantes :
      [] ; 0 :: Y ; P ++ [v] avec v >= 2 et (SM (v-2) P, ou la forme E1 avec v <> 3, ou P qui
      commence par un bloc vide) ; P ++ [1] avec P sans bloc vide. Reste : P ++ [1] avec un bloc
      vide dans P (premier passage decrit par [vide], resultat hors du moule pendant quelques passages). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia Wf_nat.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 Plongee Niveau Fond Jonction.

(* ---------- 1. Forme gelee d'un bloc vide ---------- *)

Lemma rstack_app L1 L2 l : rstack (L1 ++ L2) l = rstack L2 (rstack L1 l).
Proof. revert l. induction L1 as [|v L1 IH]; intros l; cbn [rstack]; [reflexivity | apply IH]. Qed.

(* Un chiffre 0 gele est un 1 isole. *)
Lemma rstack_zero Ls l : rstack (O :: Ls) l = rstack Ls (l <* [1]).
Proof. reflexivity. Qed.

(* Le front le traverse en 3 pas et laisse un bloc vide (trois zeros, dont le separateur). *)
Lemma traversee_zero X R : X <* [1] <{{A}} [1] *> [0;0] *> R -->* X <{{A}} [1] *> [0;0;0] *> R.
Proof. apply (traversee_bloc 0 X R). Qed.

(* Balayage vers la droite d'une liste dont le premier bloc vide est precede de m + 2 et suivi d'une
   sous-liste (b+1) Y sans bloc vide : quand la tete atteint la queue, la pile gauche est
   rstack (P m 1 (b+1) Y). *)
Theorem balayage_B V P m b Y k r : nz P -> nz (S b :: Y) ->
  V <* [0] {{A}}> blocks (P ++ S (S m) :: O :: b :: Y) *> [0] *> [1]^^(S k) *> r -->*
  rstack (P ++ m :: 1%nat :: S b :: Y) (V <* [0]) {{A}}> [0] *> [1]^^(S k) *> r.
Proof.
  intros HP HY. set (Q := [0] *> [1]^^(S k) *> r).
  rewrite blocks_app_r, blocks_cons, blocks_cons, blocks_cons.
  replace (3 * S (S m)) with (S (3 * m + 5)) by lia.
  fol (rsList P HP). replace (S (3 * m + 5)) with (3 * S (S m)) by lia.
  replace ([0] *> [1]^^(3 * S (S m)) *> [0] *> [1]^^(3 * 0) *> [0] *> [1]^^(3 * b) *> blocks Y *> Q)
    with ([0] *> [1]^^(3 * S (S m)) *> [0;0] *> [1]^^(3 * b) *> blocks Y *> Q) by reflexivity.
  fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [0; 1; 1] <* [1])
    with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1;1] <* [0] <* [1]) by reflexivity.
  replace ([1;1;1;1] *> [1]^^(3 * b) *> blocks Y *> Q)
    with ([1;1] *> [1;1] *> [1]^^(3 * b) *> blocks Y *> Q) by reflexivity.
  fol turn0.
  replace ([0;1] *> [1;1] *> [1]^^(3 * b) *> blocks Y *> Q)
    with (blocks (S b :: Y) *> Q)
    by (rewrite blocks_cons; replace (3 * S b) with (3 + 3 * b) by lia; rewrite lpow_add; reflexivity).
  subst Q. fol (rsList (S b :: Y) HY).
  rewrite rstack_app. cbn [rstack]. fin.
Qed.

(* ---------- 2. Liste vide ou bloc vide en tete au fond : replongee dans B ---------- *)

(* Variante de [bloc_vide_tete] quand la case qui suit "0 0" est un 0 (liste vide, ou deux blocs
   vides en tete) : 19 pas, memes lectures. *)
Lemma bloc_vide_tete0 l r :
  l {{A}}> [0;1;1;1;1;0;0;0] *> r -->+ l <{{A}} [1;0;0;1;1;1;1;0] *> r.
Proof. execute. Qed.

(* Quelle que soit la case s qui suit "0 1111 0 0", la tete revient en A sur le sommet de B avec un 1
   a sa droite : debut de plongee dans B. *)
Lemma tete_vide B s R1 :
  exists K, B {{A}}> [0;1;1;1;1;0;0] *> (s >> R1) -->+ K /\ plongee_depuis B K.
Proof.
  destruct s.
  - eexists. split; [apply (bloc_vide_tete0 B R1) |]. eexists. reflexivity.
  - eexists. split; [apply (bloc_vide_tete B 0 R1) |]. eexists. reflexivity.
Qed.

(* Liste qui commence par un bloc vide, suivie de n'importe quoi qui commence par un 0 (les zeros du
   fond, ou une queue qz) : les deux cases apres la marque sont 0 0. *)
Theorem fond_tete_vide B Y X' :
  exists K, B {{A}}> [0;1;1;1;1] *> blocks (O :: Y) *> (0 >> X') -->+ K /\ plongee_depuis B K.
Proof.
  destruct Y as [|y Y'].
  - remember X' as S0. destruct S0 as [s R1].
    change ([0;1;1;1;1] *> blocks [O] *> (0 >> (s >> R1))) with ([0;1;1;1;1;0;0] *> (s >> R1)).
    apply tete_vide.
  - rewrite blocks_cons, blocks_cons.
    remember ([1]^^(3 * y) *> blocks Y' *> (0 >> X')) as S0. destruct S0 as [s R1].
    change ([0;1;1;1;1] *> [0] *> [1]^^(3 * 0) *> [0] *> (s >> R1)) with ([0;1;1;1;1;0;0] *> (s >> R1)).
    apply tete_vide.
Qed.

(* Liste vide au fond : la marque est suivie des zeros du mur mange. *)
Theorem fond_liste_vide B n r : 3 <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks [] *> [0]^^n *> r -->+ K /\ plongee_depuis B K.
Proof.
  intros Hn. cbn [blocks].
  replace ([0]^^n *> r) with ([0;0] *> (0 >> ([0]^^(n - 3) *> r)))
    by (rewrite (zeros_split 3 n r); [reflexivity | lia]).
  replace ([] *> [0;0] *> (0 >> ([0]^^(n - 3) *> r))) with ([0;0] *> (0 >> ([0]^^(n - 3) *> r))) by reflexivity.
  apply tete_vide.
Qed.

(* ---------- 3. Queue T1 pour toute sous-liste du moule ---------- *)

(* Conclusion pour j = 1 : un passage existe ; la queue redevient T0, ou reste T1 avec une liste plus
   courte (regle C1) ; le resultat est une sous-liste faible ; conditions de tete sauf pour Z = []. *)
Definition Concl1 (Z : list nat) : Prop :=
  exists Z' j', pas Z 1%nat Z' j' /\ SM0 j' Z' /\
    (j' = O \/ (j' = 1%nat /\ length Z' < length Z)) /\
    (Z = [] \/ TopOk Z' j').

Lemma sm_pas1 Z : SM 1%nat Z -> Concl1 Z.
Proof.
  revert Z. apply (SM_mut 1%nat (fun R => forall Z1, R = O :: 1%nat :: Z1 -> Concl1 Z1) Concl1).
  - intros Z1 E. discriminate.
  - intros _ Z1 E. discriminate.
  - intros Z1 _ IH Z2 E. injection E as E. subst. exact IH.
  - intros P R HP HR IHR Hcond.
    destruct HR as [| Hj0 | Z1 HZ1].
    + (* R = [] : regle A, queue T0 *)
      rewrite app_nil_r. exists (P ++ [1%nat]), O. repeat split.
      * apply pas_A, HP.
      * apply SM0_nz. apply nz_app. split; [exact HP |]. apply nz_cons. split; [lia | constructor].
      * left. reflexivity.
      * destruct P as [|x P'].
        { left. reflexivity. }
        { right. split.
          - intros [E _]. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia.
          - intros E. change [1%nat; O] with ([1%nat] ++ [O]) in E. apply app_inj_tail in E as [_ E]. discriminate. }
    + discriminate.
    + (* R = 0 1 Z1 *)
      destruct (Hcond ltac:(discriminate)) as [Hne H1].
      destruct (last_digit P Hne) as [P' [n EP]]. subst P.
      apply nz_last in HP as [HP' Hn].
      destruct n as [|[|m]]; [lia | |].
      * (* n = 1 : regle C1, la queue reste T1, la liste perd deux chiffres *)
        assert (Hne' : P' <> []) by (intros E; subst; apply H1; reflexivity).
        destruct (last_digit P' Hne') as [P'' [a EP']]. subst P'.
        apply nz_last in HP' as [HP'' Ha]. destruct a as [|a]; [lia |].
        exists (P'' ++ (S a + 1 + 1) :: Z1), 1%nat. repeat split.
        { repeat rewrite <- app_assoc. apply (pas_C1 P'' a O Z1 1%nat HP''). }
        { apply SM0_app; auto. apply SM0_cons; [lia |]. apply SM_SM0, HZ1. }
        { right. split; [reflexivity |]. repeat rewrite <- app_assoc. repeat rewrite length_app. cbn. lia. }
        { right. split.
          - intros [E _]. destruct P'' as [|x [|y P'']]; cbn in E.
            + injection E as E1 E2. lia.
            + discriminate.
            + discriminate.
          - intros E. destruct P'' as [|x [|y P'']]; cbn in E.
            + injection E as E1 E2. lia.
            + injection E as E1 E2 E3. lia.
            + injection E as _ _ E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
      * (* n = m + 2 : regle B recursive sur 2 :: Z1 *)
        destruct (IHR Z1 eq_refl) as [Z1' [j1 [Hp1 [HS1 [Hj1 _]]]]].
        exists (P' ++ m :: 1%nat :: 2 :: Z1'), j1. repeat split.
        { repeat rewrite <- app_assoc.
          apply (pas_B P' m (1%nat :: Z1) 1%nat (2 :: Z1') j1 HP'). cbn.
          apply pas_prefix; [lia | exact Hp1]. }
        { destruct m as [|m].
          - exists P', (O :: 1%nat :: 2 :: Z1'). repeat split; auto. apply R_sub.
            apply SM_cons2; [lia | exact HS1].
          - apply SM0_app; auto. apply SM0_cons; [lia |]. apply SM0_cons; [lia |].
            apply SM0_cons; [lia | exact HS1]. }
        { destruct Hj1 as [Hj1 | [Hj1 Hl]].
          - left. exact Hj1.
          - right. split; [exact Hj1 |]. repeat rewrite <- app_assoc. repeat rewrite length_app. cbn. lia. }
        { right. split.
          - intros [E _]. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia.
          - intros E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
Qed.

(* Le moule a queue T1 : sous-liste, ou forme E1 "1 0 1 Z" avec Z sous-liste (comme [Moule], sans j <> 1). *)
Definition Moule1 (Z : list nat) : Prop :=
  SM 1%nat Z \/ exists Z1, SM 1%nat Z1 /\ Z = 1%nat :: O :: 1%nat :: Z1.

(* Comme [sm0_moule], sans la condition j <> 1 (instance j = 1). *)
Lemma sm0_moule1 Z : SM0 1%nat Z -> TopOk Z 1%nat -> Moule1 Z \/ exists Y, Z = O :: Y.
Proof.
  intros [P [R [HP [HR E]]]] [HT1 HT2]. subst Z.
  destruct P as [|x P].
  - destruct HR as [| Hj0 | Z1 HZ1].
    + left. left. apply (SM_intro _ [] []); [constructor | constructor | intros H; contradiction].
    + right. exists (@nil nat). reflexivity.
    + right. exists (1%nat :: Z1). reflexivity.
  - left. apply nz_cons in HP as [Hx HP].
    destruct HR as [| Hj0 | Z1 HZ1].
    + left. apply (SM_intro _ (x :: P) []).
      * apply nz_cons. split; assumption.
      * constructor.
      * intros H; contradiction.
    + discriminate.
    + destruct (list_eq_dec Nat.eq_dec (x :: P) [1%nat]) as [E1 | E1].
      * right. exists Z1. split; [exact HZ1 | rewrite E1; reflexivity].
      * left. apply (SM_intro _ (x :: P) (O :: 1%nat :: Z1)).
        { apply nz_cons. split; assumption. }
        { apply R_sub. assumption. }
        { intros _. split; [discriminate | exact E1]. }
Qed.

(* Apres un retour au mur W' de queue Tj' (j' = 0 ou 1) dont la liste est un resultat brut avec les
   conditions de tete : arrivee dans le moule (j' = 0), ou debut de plongee, ou (j' = 1) une liste du
   moule a queue T1 strictement plus courte, a traiter par recurrence. *)
Theorem jonction_T1_sm Z : forall W n R, Moule1 Z -> 12 + 4 * length Z <= n ->
  exists K, retour_g W 6 Z 1%nat n R -->+ K /\ arrivee (4 + 4 * length Z) n R K.
Proof.
  pattern Z. apply (well_founded_ind (well_founded_ltof _ (@length nat))). clear Z.
  intros Z IH W n R HM Hn.
  (* Suite commune : apres un passage (ou E1 puis E2) qui a consomme k <= 4 zeros, mur W', liste Z'
     avec queue j', resultat brut [SM0] et conditions de tete, et |Z'| < |Z| si j' = 1. *)
  assert (Suite : forall W' Z' j' k, k <= 4 -> SM0 j' Z' -> TopOk Z' j' ->
            (j' = O \/ (j' = 1%nat /\ length Z' < length Z)) ->
            exists K, retour_g W' 6 Z' j' (n - k) R -->* K /\ arrivee (4 + 4 * length Z) n R K).
  { intros W' Z' j' k Hk HS0 HT Hj'.
    destruct Hj' as [Hj' | [Hj' Hl]].
    - subst j'.
      destruct (suite_retour_g W' 6 ltac:(left; reflexivity) Z' O (n - k) R HS0 ltac:(lia) HT) as [HM' | [r' Hr]].
      + eexists. split; [apply evstep_refl'; reflexivity |].
        left. exists W', Z', O, k. split; [lia | split; [reflexivity | exact HM']].
      + eexists. split; [apply progress_evstep; exact Hr |]. right. exists W'. eexists. reflexivity.
    - subst j'.
      destruct (sm0_moule1 Z' HS0 HT) as [HM' | [Y EY]].
      + destruct (IH Z' Hl W' (n - k) R HM' ltac:(lia)) as [K [HK Ha]].
        exists K. split; [apply progress_evstep; exact HK |].
        apply (arrivee_mono (4 + 4 * length Z' + k)); [lia |]. apply arrivee_shift. exact Ha.
      + subst Z'.
        destruct (fin_niveau_bloc_vide_g W' 6 ltac:(left; reflexivity) Y 1%nat (n - k) R (SM0_zero_headok _ Y HS0)) as [R' [_ Hr]].
        eexists. split; [apply progress_evstep; exact Hr |]. right. exists W'. eexists. reflexivity. }
  destruct HM as [HS | [Z1 [HZ1 EZ]]].
  - (* sous-liste *)
    destruct (sm_pas1 Z HS) as [Z' [j' [Hp [HS0 [Hj' [HZ | HT]]]]]].
    + subst Z. destruct (vide_T1_plongee W n R ltac:(lia)) as [r' Hr].
      eexists. split; [exact Hr |]. right. eexists. eexists. reflexivity.
    + destruct (passage_g W 6 ltac:(left; reflexivity) Z 1%nat Z' j' n R Hp ltac:(lia)) as [k [Hk H1]].
      destruct (Suite (W <* [1;1;1]) Z' j' k Hk HS0 HT Hj') as [K [H2 Ha]].
      exists K. split; [eapply progress_evstep_trans; [exact H1 | exact H2] | exact Ha].
  - (* forme E1 : E1 puis E2 sur Z1 *)
    subst Z.
    destruct (sm_pas1 Z1 HZ1) as [Z1' [j1 [Hp [HS0 [Hj1 [HZ | HT]]]]]].
    + (* Z1 = [] : [] T1 -> [1] T0, puis la liste [1] avec T0 plonge *)
      subst Z1. clear Hp HS0 Hj1.
      assert (Hp : pas [] 1%nat [1%nat] O) by (apply (pas_A [] 1%nat); constructor).
      destruct (E1_E2_g W 6 ltac:(left; reflexivity) [] 1%nat [1%nat] O n R Hp ltac:(lia)) as [k [Hk H1]].
      destruct (liste_1_plongee (mur3 (W <* [1;1;1])) (n - k) R ltac:(lia)) as [r' H2].
      eexists. split; [eapply progress_trans; [exact H1 | exact H2] |]. right. eexists. eexists. reflexivity.
    + destruct (E1_E2_g W 6 ltac:(left; reflexivity) Z1 1%nat Z1' j1 n R Hp ltac:(lia)) as [k [Hk H1]].
      assert (Hj1' : j1 = O \/ (j1 = 1%nat /\ length Z1' < length (1%nat :: O :: 1%nat :: Z1))).
      { destruct Hj1 as [Hj1 | [Hj1 Hl]]; [left; exact Hj1 | right; split; [exact Hj1 | cbn; lia]]. }
      destruct (Suite (mur3 (W <* [1;1;1])) Z1' j1 k Hk HS0 HT Hj1') as [K [H2 Ha]].
      exists K. split; [eapply progress_evstep_trans; [exact H1 | exact H2] | exact Ha].
Qed.

(* ---------- 4. Totalite de la jonction pour les listes du moule au fond ---------- *)

(* Ce qui peut se trouver devant le dernier chiffre v = k + 2 d'une liste gelee : une liste du moule
   avec la queue T k (sous-liste ou forme E1, k <> 1), une liste du moule a queue T1 (k = 1), la
   liste [1] avec T0, ou une liste qui commence par un bloc vide. *)
Definition devant (P : list nat) (k : nat) : Prop :=
  Moule P k \/ (k = 1%nat /\ Moule1 P) \/ (P = [1%nat] /\ k = O) \/ (exists Y, P = O :: Y).

(* Toute sous-liste du moule, toute forme E1 et toute liste a bloc vide en tete sont "devant". *)
Lemma devant_sm P k : SM k P \/ (exists Z, SM k Z /\ P = 1%nat :: O :: 1%nat :: Z) \/ (exists Y, P = O :: Y) -> devant P k.
Proof.
  intros [HS | [[Z [HZ E]] | HY]].
  - destruct (Nat.eq_dec k 1) as [Ek | Ek].
    + subst k. right. left. split; [reflexivity | left; exact HS].
    + destruct (list_eq_dec Nat.eq_dec P [1%nat]) as [EP | EP].
      * destruct k as [|k].
        { right. right. left. split; [exact EP | reflexivity]. }
        { left. split; [exact Ek |]. split; [intros [_ E]; discriminate |]. left. exact HS. }
      * left. split; [exact Ek |]. split; [intros [E _]; exact (EP E) |]. left. exact HS.
  - destruct (Nat.eq_dec k 1) as [Ek | Ek].
    + subst k. right. left. split; [reflexivity | right; exists Z; split; [exact HZ | exact E]].
    + left. split; [exact Ek |]. split; [intros [E1 _]; subst P; discriminate |]. right. exists Z. split; [exact HZ | exact E].
  - right. right. right. exact HY.
Qed.

(* Dernier chiffre v = k + 2 : la configuration du fond EST un retour au mur de queue T k ; puis le
   theoreme des niveaux (moule), la queue T1 ([jonction_T1_sm]), la liste [1] ou le bloc vide en tete. *)
Theorem jonction_devant B P k n r : devant P k -> 12 + 4 * length P <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks (P ++ [S (S k)]) *> [0]^^n *> r -->* K /\ arrivee (8 + 4 * length P) n r K.
Proof.
  intros Hd Hn. rewrite (jonction_v2 B P k n r).
  destruct Hd as [HM | [[Ek HM1] | [[EP Ek] | [Y EY]]]].
  - destruct (niveau_g B 6 ltac:(left; reflexivity) P k n r HM ltac:(lia)) as [k' [W' [K [Hk' [_ [HK Hres]]]]]].
    exists K. split; [apply progress_evstep; exact HK |].
    destruct Hres as [[Ls' [j' [EK HM']]] | Hpl].
    + left. exists W', Ls', j', k'. split; [lia | split; [exact EK | exact HM']].
    + right. exists W'. exact Hpl.
  - subst k. destruct (jonction_T1_sm P B n r HM1 Hn) as [K [HK Ha]].
    exists K. split; [apply progress_evstep; exact HK |]. apply (arrivee_mono (4 + 4 * length P)); [lia | exact Ha].
  - subst P k. destruct (liste_1_plongee B n r ltac:(lia)) as [r' Hr].
    eexists. split; [apply progress_evstep; exact Hr |]. right. eexists. eexists. reflexivity.
  - subst P. destruct (fond_tete_vide B Y ([1]^^(6 + 3 * k) *> [0]^^n *> r)) as [K [HK Hpl]].
    exists K. split; [apply progress_evstep; exact HK |]. right. exists B. exact Hpl.
Qed.

(* La liste gelee au fond : vide ; bloc vide en tete ; P ++ [v] avec v >= 2 et P "devant" ;
   P ++ [1] avec P sans bloc vide. *)
Definition gelee (Ls : list nat) : Prop :=
  Ls = [] \/ (exists Y, Ls = O :: Y) \/ (exists P k, Ls = P ++ [S (S k)] /\ devant P k)
  \/ (exists P, Ls = P ++ [1%nat] /\ nz P).

Theorem jonction_totale_moule B Ls n r : gelee Ls -> 16 + 4 * length Ls <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks Ls *> [0]^^n *> r -->* K /\ arrivee (8 + 4 * length Ls) n r K.
Proof.
  intros Hg Hn. destruct Hg as [E | [[Y E] | [[P [k [E Hd]]] | [P [E HP]]]]]; subst Ls.
  - destruct (fond_liste_vide B n r ltac:(lia)) as [K [HK Hpl]].
    exists K. split; [apply progress_evstep; exact HK |]. right. exists B. exact Hpl.
  - replace ([0]^^n *> r) with (0 >> ([0]^^(n - 1) *> r))
      by (rewrite (zeros_split 1 n r); [reflexivity | lia]).
    destruct (fond_tete_vide B Y ([0]^^(n - 1) *> r)) as [K [HK Hpl]].
    exists K. split; [apply progress_evstep; exact HK |]. right. exists B. exact Hpl.
  - destruct (jonction_devant B P k n r Hd ltac:(rewrite length_app in Hn; cbn in Hn; lia)) as [K [HK Ha]].
    exists K. split; [exact HK |]. apply (arrivee_mono (8 + 4 * length P)); [rewrite length_app; cbn; lia | exact Ha].
  - destruct (jonction_totale_nz B (P ++ [1%nat]) n r) as [K [HK Ha]].
    + apply nz_app. split; [exact HP |]. apply nz_cons. split; [lia | constructor].
    + destruct P; discriminate.
    + lia.
    + exists K. split; [exact HK |]. apply (arrivee_mono 8); [lia | exact Ha].
Qed.

(* Enchainement complet : plongee, debris, fond, jonction, pour toute liste gelee du moule. *)
Corollary fond_jonction_moule Ls B n r : gelee Ls -> 16 + 4 * length Ls <= n ->
  exists K, debut_plongee (rstack Ls (B <* [0;0])) (S n) r -->+ K /\ arrivee (8 + 4 * length Ls) n r K.
Proof.
  intros Hg Hn. destruct (jonction_totale_moule B Ls n r Hg Hn) as [K [HK Ha]].
  exists K. split; [| exact Ha]. eapply progress_evstep_trans; [apply fond_niveau | exact HK].
Qed.
