(* Machine 2 : fermeture de la famille PS0 avec la marque k (session 2 de PLAN_K.md, 9 decembre 2026).

   Point de depart : la configuration generale  retour_k W k c Ls j n R  (DefsK.v) et les trois mecanismes
   prouves pour tout k : passage (passage_k), pont (pont_k_bloc, pont_k_00, pont_k_vide) et fusion (fusion_10_k_g, fusion_10_k_vide). Ici on les enchaine par
   recurrence forte sur la longueur de la liste. La famille est PS0 (PM.v) : une liste de PM, ou un bloc vide suivi
   d'une liste de PM. Elle est stable sous les trois mecanismes :
     - passage (ps_pas) : une liste de PM sans tete "1 0" a un pas dont le resultat est dans PS0 ;
     - fusion (PS_10_tail, PS_cons_inv) : apres "1 0 x" la queue est dans PS0, sauf pour la liste [1; 0; x; 0; 0]
       (x >= 2) dont la queue [0; 0] est traitee a part par le pont puis un retour ordinaire de liste vide ;
     - pont (PS_head_nz, PS_cons_inv) : "0 :: Z1" avec PS Z1 est [0] ou "0 (y+1) Y'" avec Y' dans PS0 ou [0; 0].

   Les murs produits sont decrits par la grammaire inductive MurK W : W lui-meme, W' 111, mur_k m W', mur_pont m W'.

   Theoreme principal [fermeture_k] : depuis  retour_k W (S m) c Ls j n R  (offset c, PS0 Ls, n >= 4), la machine
   atteint sans s'arreter soit un retour au mur ordinaire  retour_g W' c Ls' j' (n - k') R  (k' <= 4, PS0 Ls',
   MurK W W'), soit un debut de plongee sur un mur W' de la grammaire.

   Cas k = 1 [fermeture_pm_complete] : depuis tout retour au mur ordinaire dont la liste est dans PM, sans aucune
   exception, la machine atteint un retour au mur ordinaire de liste dans PM sur un mur de la grammaire, ou un
   debut de plongee sur un tel mur. Les deux cas restants de FermeturePM.reste_pm3 et la restriction PM2 ne sont
   donc plus necessaires ([reste_pm3_clos]).

   Ce qui n'est PAS prouve ici : la plongee sur un mur W' <> W 111 (les murs mur_k et mur_pont contiennent des 0 ;
   session 3, PlongeeK.v), et l'arrivee au fond (jonction, Jonction*.v, inchangee). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule Plongee Niveau PM F19 F19Vide F1010 FermeturePM Table11 DefsK.

(* ---------- La grammaire des murs ---------- *)
Inductive MurK (W : side) : side -> Prop :=
| MurK_refl : MurK W W
| MurK_111 : forall W', MurK W W' -> MurK W (W' <* [1;1;1])
| MurK_k : forall W' m, MurK W W' -> MurK W (mur_k m W')
| MurK_pont : forall W' m, MurK W W' -> MurK W (mur_pont m W').

Lemma MurK_trans W W' W'' : MurK W W' -> MurK W' W'' -> MurK W W''.
Proof.
  intros H1 H2. induction H2 as [| V HV IH | V m HV IH | V m HV IH].
  - exact H1.
  - apply MurK_111. exact IH.
  - apply MurK_k. exact IH.
  - apply MurK_pont. exact IH.
Qed.

(* Les deux murs d'un seul mecanisme. *)
Lemma MurK_k1 W m : MurK W (mur_k m W).
Proof. apply MurK_k, MurK_refl. Qed.

Lemma MurK_pont1 W m : MurK W (mur_pont m W).
Proof. apply MurK_pont, MurK_refl. Qed.

(* ---------- Un lemme de plus sur la famille ---------- *)

(* Ce qui suit le premier chiffre d'une liste de PM : dans PS0, ou exactement [0; 0] (liste [a; 0; 0], a >= 2). *)
Lemma PS_cons_inv x X' : PS (x :: X') -> PS0 X' \/ X' = [O; O].
Proof.
  intros H. inversion H as [P R HP HR Hc E | P a HP Ha E].
  - destruct P as [|p P0].
    + cbn in E. subst R. exfalso. apply (Hc ltac:(discriminate)). reflexivity.
    + cbn in E. injection E as E1 E2. subst p X'. apply nz_cons in HP as [_ HP0].
      destruct P0 as [|q P1].
      * cbn. destruct HR as [| Z HZ].
        { left. left. exact PS_nil. }
        { left. right. exists Z. auto. }
      * left. left. apply PS_intro; [exact HP0 | exact HR | discriminate].
  - destruct P as [|p P0].
    + cbn in E. injection E as E1 E2. subst X'. right. reflexivity.
    + cbn in E. injection E as E1 E2. subst p X'. apply nz_cons in HP as [_ HP0].
      left. left. apply PS_zz; assumption.
Qed.

(* ---------- La sortie d'une fermeture avec marque k ---------- *)

(* Retour au mur ordinaire (marque 1) sur un mur de la grammaire, liste dans PS0, k' <= 4 zeros consommes ;
   ou debut de plongee sur un mur de la grammaire. *)
Definition sortie_k (W : side) (c n : nat) (R : side) (K : Q * tape) : Prop :=
  (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PS0 Ls')
  \/ (exists W', MurK W W' /\ plongee_depuis W' K).

Lemma sortie_k_mono W W' c n R K : MurK W W' -> sortie_k W' c n R K -> sortie_k W c n R K.
Proof.
  intros HW [[W'' [Ls' [j' [k' [HW' H]]]]] | [W'' [HW' H]]].
  - left. exists W'', Ls', j', k'. split; [exact (MurK_trans W W' W'' HW HW') | exact H].
  - right. exists W''. split; [exact (MurK_trans W W' W'' HW HW') | exact H].
Qed.

(* Un retour ordinaire sans zero consomme est une sortie. *)
Lemma sortie_k_retour W W' c n R Ls' j' : MurK W W' -> PS0 Ls' ->
  sortie_k W c n R (retour_g W' c Ls' j' n R).
Proof.
  intros HW HL. left. exists W', Ls', j', O. split; [exact HW |]. split; [lia |].
  split; [rewrite Nat.sub_0_r; reflexivity | exact HL].
Qed.

(* ---------- Le theoreme, par recurrence forte sur la longueur de la liste ---------- *)
Lemma fermeture_k_n c (Hc : offset c) n R (Hn : 4 <= n) :
  forall N Ls, length Ls < N -> forall W m j, PS0 Ls ->
  exists K, retour_k W (S m) c Ls j n R -->+ K /\ sortie_k W c n R K.
Proof.
  induction N as [|N IH]; intros Ls Hlen W m j HL; [lia |].
  destruct HL as [HPS | [Z1 [HZ1 E]]].
  - (* Ls dans PM *)
    destruct (tete10_dec Ls) as [[X EX] | Ht].
    + (* "1 0" en tete : fusion de la marque *)
      subst Ls. pose proof (PS_10_tail X HPS) as HX.
      destruct X as [|x X'].
      * (* [1; 0] : la marque fusionne avec la queue, plongee sur mur_k m W *)
        destruct (fusion_10_k_vide_plongee W m c Hc j n R Hn) as [K [HK Hpl]].
        exists K. split; [exact HK |]. right. exists (mur_k m W). split; [apply MurK_k1 | exact Hpl].
      * destruct (PS_cons_inv x X' HX) as [HX' | EX'].
        { (* 1 0 x X' avec X' dans PS0 : marque x + 2 devant X' sur mur_k m W, puis recurrence *)
          destruct (IH X' ltac:(cbn in Hlen; lia) (mur_k m W) (S x) j HX') as [K [HK Hs]].
          exists K. split.
          - eapply progress_trans; [apply fusion_10_k_g | exact HK].
          - apply (sortie_k_mono W (mur_k m W)); [apply MurK_k1 | exact Hs]. }
        { (* [1; 0; x; 0; 0] : fusion (marque x + 2 devant [0; 0]), pont, retour ordinaire de liste vide *)
          subst X'. exists (retour_g (mur_pont x (mur_k m W)) c [] j n R). split.
          - eapply progress_trans; [apply fusion_10_k_g | apply pont_k_00].
          - apply sortie_k_retour; [apply MurK_pont, MurK_k1 | left; exact PS_nil]. }
    + (* pas de "1 0" en tete : un passage, resultat dans PS0 sur mur_k m W *)
      destruct (ps_pas Ls HPS Ht j) as [Ls' [j' [Hp HL']]].
      destruct (passage_k W c Hc m Ls j Ls' j' n R Hp Hn) as [k' [Hk H]].
      exists (retour_g (mur_k m W) c Ls' j' (n - k') R). split; [exact H |].
      left. exists (mur_k m W), Ls', j', k'. split; [apply MurK_k1 |]. split; [exact Hk |].
      split; [reflexivity | exact HL'].
  - (* Ls = 0 :: Z1 avec Z1 dans PM *)
    subst Ls. destruct m as [|m'].
    + (* marque 1 : fin de niveau par bloc vide, plongee sur W *)
      destruct (fin_niveau_bloc_vide_g W c Hc Z1 j n R (PS_headok Z1 HZ1)) as [R' [_ Hr]].
      exists (W <{{A}} [1;0;0;1;1;1;1] *> [1] *> R'). split; [exact Hr |].
      right. exists W. split; [apply MurK_refl |]. exists ([0;0;1;1;1;1] *> [1] *> R'). reflexivity.
    + (* marque m' + 2 : le pont *)
      destruct Z1 as [|y Y'].
      * (* [0] : la marque 1 fusionne avec la queue, plongee sur mur_pont m' W *)
        destruct (pont_k_vide_plongee W m' c Hc j n R Hn) as [K [HK Hpl]].
        exists K. split; [exact HK |]. right. exists (mur_pont m' W). split; [apply MurK_pont1 | exact Hpl].
      * pose proof (PS_head_nz y Y' HZ1) as Hy. destruct y as [|y']; [lia |].
        destruct (PS_cons_inv (S y') Y' HZ1) as [HY' | EY'].
        { (* 0 (y'+1) Y' avec Y' dans PS0 : marque y' + 2 devant Y' sur mur_pont m' W, puis recurrence *)
          destruct (IH Y' ltac:(cbn in Hlen; lia) (mur_pont m' W) (S y') j HY') as [K [HK Hs]].
          exists K. split.
          - eapply progress_trans; [apply pont_k_bloc | exact HK].
          - apply (sortie_k_mono W (mur_pont m' W)); [apply MurK_pont1 | exact Hs]. }
        { (* [0; y'+1; 0; 0] : pont (marque y' + 2 devant [0; 0]), second pont, retour ordinaire de liste vide *)
          subst Y'. exists (retour_g (mur_pont y' (mur_pont m' W)) c [] j n R). split.
          - eapply progress_trans; [apply pont_k_bloc | apply pont_k_00].
          - apply sortie_k_retour; [apply MurK_pont, MurK_pont1 | left; exact PS_nil]. }
Qed.

Theorem fermeture_k W m c (Hc : offset c) Ls j n R : PS0 Ls -> 4 <= n ->
  exists K, retour_k W (S m) c Ls j n R -->+ K /\ sortie_k W c n R K.
Proof. intros HL Hn. apply (fermeture_k_n c Hc n R Hn (S (length Ls)) Ls (Nat.lt_succ_diag_r _) W m j HL). Qed.

(* La forme developpee de l'enonce, sans [sortie_k]. *)
Corollary fermeture_k_dev W m c (Hc : offset c) Ls j n R : PS0 Ls -> 4 <= n ->
  exists K, retour_k W (S m) c Ls j n R -->+ K /\
    ( (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PS0 Ls')
      \/ exists W', MurK W W' /\ plongee_depuis W' K ).
Proof. exact (fermeture_k W m c Hc Ls j n R). Qed.

(* ---------- Le cas k = 1 : la famille PM est fermee, sans exception ---------- *)

(* Depuis tout retour au mur ordinaire dont la liste est dans PM (n >= 4 zeros, offset c) : la machine atteint sans
   s'arreter un retour au mur ordinaire de liste dans PM sur un mur W' de la grammaire (k' <= 4 zeros consommes),
   ou un debut de plongee sur un tel mur. Aucune hypothese sur la tete de la liste. *)
Theorem fermeture_pm_complete W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  exists W' K, MurK W W' /\ retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j' k', k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros HL Hn. destruct (fermeture_k W 0 c Hc Ls j n R (or_introl HL) Hn) as [K [HK Hs]].
  rewrite retour_k_1 in HK.
  destruct Hs as [[W' [Ls' [j' [k' [HW [Hk [E HL']]]]]]] | [W' [HW Hpl]]].
  - subst K. destruct (sortie_ps0 W' c Hc Ls' j' (n - k') R HL') as [K' [HK' Hres]].
    exists W', K'. split; [exact HW |]. split; [eapply progress_evstep_trans; [exact HK | exact HK'] |].
    destruct Hres as [[Ls'' [j'' [E' HM]]] | Hpl]; [left; exists Ls'', j'', k'; auto | right; exact Hpl].
  - exists W', K. auto.
Qed.

(* Le cas const 0. *)
Corollary fermeture_pm_complete_r0 W c (Hc : offset c) Ls j : PM Ls j ->
  exists W' K, MurK W W' /\ retour W c Ls j -->+ K /\
    ( (exists Ls' j', K = retour W' c Ls' j' /\ PM Ls' j') \/ plongee_depuis W' K ).
Proof.
  intros HL. destruct (fermeture_pm_complete W c Hc Ls j 4 (const 0) HL (le_n 4)) as [W' [K [HW [HK Hres]]]].
  rewrite retour_g_const_any in HK. exists W', K. split; [exact HW |]. split; [exact HK |].
  destruct Hres as [[Ls' [j' [k' [_ [E HM']]]]] | Hpl].
  - left. exists Ls', j'. rewrite retour_g_const_any in E. auto.
  - right. exact Hpl.
Qed.

(* Les deux cas restants de FermeturePM.fermeture_pm_g3 sont clos : ils sont dans PM, donc couverts. *)
Corollary reste_pm3_clos W c (Hc : offset c) Ls j n R : reste_pm3 Ls j -> PM Ls j -> 4 <= n ->
  exists W' K, MurK W W' /\ retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j' k', k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof. intros _ HL Hn. exact (fermeture_pm_complete W c Hc Ls j n R HL Hn). Qed.

(* ---------- Les tetes "1 0 x 0 ..." et la table des onze configurations ----------
   Avec la marque k, "1 0 x 0 0 Y'" est une fusion puis un pont puis un retour ordinaire de liste Y', pour tout Y' :
   le mecanisme ne demande pas que la liste soit dans PM. *)
Theorem fusion_pont_00 W m c x Y' j n R :
  retour_k W (S m) c (1%nat :: O :: x :: O :: O :: Y') j n R -->+ retour_g (mur_pont x (mur_k m W)) c Y' j n R.
Proof. eapply progress_trans; [apply fusion_10_k_g | apply pont_k_00]. Qed.

(* Huit des onze listes de Table11 sont dans PM ; les trois autres ([1;0;2;0;0;2;0;x]) contiennent "0 0" suivi
   d'autres chiffres, ce que PM interdit : elles relevent de [fusion_pont_00] avec Y' = [2; 0; x] dans PM. *)
Ltac ps_concret :=
  repeat match goal with
  | |- PS [] => exact PS_nil
  | |- PS (?a :: O :: O :: nil) => apply (PS_zz [] a); [constructor | lia]
  | |- PS (?a :: O :: ?Z) => apply (PS_intro [a] (O :: Z)); [apply nz_single; lia | apply PR_sub | discriminate]
  | |- PS (?a :: ?Z) => apply PS_cons; [lia |]
  end.

Lemma table11_PS c Ls : In (c, Ls) table11 ->
  PS Ls \/ exists x Y', Ls = 1%nat :: O :: x :: O :: O :: Y' /\ PS Y'.
Proof.
  intros Hin. unfold table11 in Hin. cbn in Hin.
  repeat match goal with
  | H : (_, _) = (_, _) \/ _ |- _ => destruct H as [E | H]; [injection E as Ec El; subst c Ls |]
  | H : False |- _ => contradiction
  end.
  - left. ps_concret.
  - left. ps_concret.
  - right. exists 2, [2; O; 1%nat]. split; [reflexivity | ps_concret].
  - right. exists 2, [2; O; 2]. split; [reflexivity | ps_concret].
  - right. exists 2, [2; O; 4]. split; [reflexivity | ps_concret].
  - left. ps_concret.
  - left. ps_concret.
  - left. ps_concret.
  - left. ps_concret.
  - left. ps_concret.
  - left. ps_concret.
Qed.

(* Les onze configurations comme consequences ordinaires : depuis chacune, la machine atteint une sortie (retour
   ordinaire de liste dans PM sur un mur de la grammaire, ou debut de plongee sur un tel mur). Table11.v dit plus
   (debut de plongee sur W lui-meme, apres la traversee des murs marques) : ce "plus" est l'objet de la session 3. *)
Theorem table11_sortie W c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists K, retour_g W c Ls O n R -->+ K /\ sortie_k W c n R K.
Proof.
  intros Hin Hn. assert (Hc : offset c).
  { unfold table11 in Hin. cbn in Hin. unfold offset.
    repeat match goal with
    | H : (_, _) = (_, _) \/ _ |- _ => destruct H as [E | H]; [injection E as Ec _; subst c; auto |]
    | H : False |- _ => contradiction
    end. }
  destruct (table11_PS c Ls Hin) as [HPS | [x [Y' [E HY']]]].
  - destruct (fermeture_k W 0 c Hc Ls O n R (or_introl HPS) Hn) as [K [HK Hs]].
    rewrite retour_k_1 in HK. exists K. auto.
  - subst Ls. rewrite <- (retour_k_1 W c _ O n R).
    exists (retour_g (mur_pont x (mur_k 0 W)) c Y' O n R). split; [apply fusion_pont_00 |].
    apply sortie_k_retour; [apply MurK_pont, MurK_k1 | left; exact HY'].
Qed.
