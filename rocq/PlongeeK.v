(* Machine 2 : plongee a travers les murs de la grammaire MurK (session 3 de PLAN_K.md, 9 decembre 2026).

   Les murs produits par les trois mecanismes (FermetureK.MurK) sont  W,  W' 111,  mur_k m W' = W' 1 (110)^m 11
   et  mur_pont m W' = W' 1 (110)^m 1110.  Ils contiennent des 0 : la plongee de Plongee.v (lemme eat, que des 1)
   ne suffit pas. Ici le front de plongee (tete en A sur le sommet du mur, puis  1 0 0  a sa droite) traverse
   chaque piece en ne lisant que ces trois cases, et laisse des debris a droite (traces au simulateur, puis prouves) :
     - une piece 111 (ou mur_k 0)       : debris  0 0 0                 (eat) ;
     - une piece 1 (110)^m 11 (mur_k m)  : debris  0 1^(3m) 0 0          (eat1 x2, pile_sweep, eat1) ;
     - une piece 1 (110)^m 1110 (mur_pont m) : debris  0 1^(3m) 0 111   (traversee_1110, pile_sweep, eat1).
   Le nombre de cases est conserve : une piece de p cases laisse p cases de debris.
   Avec le front  1 0 0 0  on retrouve la description de PLAN_K.md : 000, 1^(3m) 000, 1^(3m) 0 1110.
   Les debris de la piece interieure (la plus proche de W) sont les plus proches du front ; ceux de la piece
   exterieure sont les plus loin, juste avant ce qui etait a droite au debut.

   Pour decrire exactement les debris, un mur de la grammaire est ecrit comme une liste de pieces (piece,
   mur_de : la tete de la liste est la piece exterieure) ; MurK_pieces fait le lien avec l'inductif MurK.
   Theoreme principal [plongee_murk] : depuis un debut de plongee  W' <A 1 0 0 r  sur un mur W' = mur_de W ps,
   la machine atteint  W <A 1 0 0 (debris ps) r.  [plongee_murk_fond] : puis le mur W = W0 1^n 1 lui-meme est mange.

   Seconde partie : la fermeture avec la marque k, reprise avec une sortie plus precise (sortie_kp : la forme du
   ruban droit au debut de plongee est enregistree), puis le theoreme [fermeture_pm_W] : depuis tout retour au mur
   ordinaire de liste dans PM, la machine atteint un retour ordinaire de liste dans PM sur un mur de la grammaire,
   ou un debut de plongee sur W lui-meme avec le ruban droit  1 0 0 (debris ps) r0,  r0 de l'une des deux formes
   [reste_plongee]. Les onze configurations de Table11.v : [table11_W]. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Niveau PM F19 F19Vide F1010 FermeturePM Table11 DefsK FermetureK.

(* ---------- Les pieces de la grammaire et leurs debris ---------- *)
Inductive piece : Type :=
| P111 : piece                (* W' 111 *)
| Pk : nat -> piece           (* mur_k m W' = W' 1 (110)^m 11 *)
| Ppont : nat -> piece.       (* mur_pont m W' = W' 1 (110)^m 1110 *)

Definition pose (p : piece) (W : side) : side :=
  match p with
  | P111 => W <* [1;1;1]
  | Pk m => mur_k m W
  | Ppont m => mur_pont m W
  end.

(* Le mur construit par une liste de pieces : la tete de la liste est la piece exterieure (la plus proche de la tete). *)
Fixpoint mur_de (W : side) (ps : list piece) : side :=
  match ps with [] => W | p :: ps => pose p (mur_de W ps) end.

(* Debris d'une piece, lus du front vers la droite, pour le front  1 0 0. *)
Definition debris_piece (p : piece) : list Sym :=
  match p with
  | P111 => [0;0;0]
  | Pk m => [0] ++ [1]^^(3 * m) ++ [0;0]
  | Ppont m => [0] ++ [1]^^(3 * m) ++ [0;1;1;1]
  end.

(* Debris d'un mur : ceux de la piece interieure d'abord. *)
Fixpoint debris (ps : list piece) : list Sym :=
  match ps with [] => [] | p :: ps => debris ps ++ debris_piece p end.

Lemma mur_de_app W ps qs : mur_de W (ps ++ qs) = mur_de (mur_de W qs) ps.
Proof. induction ps as [|p ps IH]; cbn; [reflexivity | rewrite IH; reflexivity]. Qed.

(* Lien avec la grammaire inductive. *)
Lemma MurK_pieces W W' : MurK W W' -> exists ps, W' = mur_de W ps.
Proof.
  intros H. induction H as [| V HV [ps E] | V m HV [ps E] | V m HV [ps E]].
  - exists (@nil piece). reflexivity.
  - exists (P111 :: ps). cbn. rewrite E. reflexivity.
  - exists (Pk m :: ps). cbn. rewrite E. reflexivity.
  - exists (Ppont m :: ps). cbn. rewrite E. reflexivity.
Qed.

Lemma pieces_MurK W ps : MurK W (mur_de W ps).
Proof.
  induction ps as [|p ps IH]; cbn.
  - apply MurK_refl.
  - destruct p; cbn; [apply MurK_111 | apply MurK_k | apply MurK_pont]; exact IH.
Qed.

(* ---------- Traversee d'une piece par le front de plongee  1 0 0 ---------- *)

(* Trois 1 : eat. *)
Lemma traversee_111 l r : l <* [1;1;1] <{{A}} [1;0;0] *> r -->* l <{{A}} [1;0;0] *> [0;0;0] *> r.
Proof. execute. Qed.

(* Deux 1 (le sommet 11 de mur_k). *)
Lemma traversee_11 l r : l <* [1;1] <{{A}} [1;0;0] *> r -->* l <{{A}} [1;0;0] *> [0;0] *> r.
Proof. execute. Qed.

(* Un bloc 1110 (le sommet de mur_pont, ecrit [0;1;1;1] vers la tete) : seules les cases 1 0 0 sont lues. *)
Lemma traversee_1110 l r : l <* [0;1;1;1] <{{A}} [1;0;0] *> r -->* l <{{A}} [1;0;0] *> [0;1;1;1] *> r.
Proof. execute. Qed.

(* mur_k m l = l 1 (110)^m 11 : debris  0 1^(3m) 0 0. *)
Theorem traversee_murk m l r :
  mur_k m l <{{A}} [1;0;0] *> r -->* l <{{A}} [1;0;0] *> [0] *> [1]^^(3 * m) *> [0;0] *> r.
Proof.
  unfold mur_k. fol traversee_11.
  replace ([1;0;0] *> [0;0] *> r) with ([1;0;0] *> ([0;0] *> r)) by reflexivity.
  fol (pile_sweep m).
  replace ([1;0;0] *> [1]^^(3 * m) *> [0;0] *> r) with ([1] *> [0;0] *> [1]^^(3 * m) *> [0;0] *> r) by reflexivity.
  fol eat1. fin.
Qed.

(* mur_pont m l = l 1 (110)^m 1110 : debris  0 1^(3m) 0 111. *)
Theorem traversee_pont m l r :
  mur_pont m l <{{A}} [1;0;0] *> r -->* l <{{A}} [1;0;0] *> [0] *> [1]^^(3 * m) *> [0;1;1;1] *> r.
Proof.
  unfold mur_pont. fol traversee_1110.
  replace ([1;0;0] *> [0;1;1;1] *> r) with ([1;0;0] *> ([0;1;1;1] *> r)) by reflexivity.
  fol (pile_sweep m).
  replace ([1;0;0] *> [1]^^(3 * m) *> [0;1;1;1] *> r)
    with ([1] *> [0;0] *> [1]^^(3 * m) *> [0;1;1;1] *> r) by reflexivity.
  fol eat1. fin.
Qed.

(* Une piece quelconque. *)
Theorem traversee_piece p l r :
  pose p l <{{A}} [1;0;0] *> r -->* l <{{A}} [1;0;0] *> debris_piece p *> r.
Proof.
  destruct p as [| m | m]; cbn [pose debris_piece].
  - apply traversee_111.
  - fol (traversee_murk m). fin.
  - fol (traversee_pont m). fin.
Qed.

(* ---------- La plongee a travers tout le mur ---------- *)

(* Depuis un debut de plongee (front 1 0 0) sur mur_de W ps : debut de plongee sur W, debris exacts a droite. *)
Theorem plongee_pieces ps : forall W r,
  mur_de W ps <{{A}} [1;0;0] *> r -->* W <{{A}} [1;0;0] *> debris ps *> r.
Proof.
  induction ps as [|p ps IH]; intros W r; cbn [mur_de debris].
  - fin.
  - fol traversee_piece. fol IH. rewrite Str_app_assoc. fin.
Qed.

(* Forme avec la grammaire inductive. *)
Theorem plongee_murk W W' : MurK W W' ->
  exists ps, W' = mur_de W ps /\
  forall r, W' <{{A}} [1;0;0] *> r -->* W <{{A}} [1;0;0] *> debris ps *> r.
Proof.
  intros H. destruct (MurK_pieces W W' H) as [ps E]. exists ps. split; [exact E |].
  intros r. subst W'. apply plongee_pieces.
Qed.

(* Avec le front  1 0 0 0  de PLAN_K.md : debris 000, 1^(3m) 000, 1^(3m) 0 1110 (meme ruban, autre decoupage). *)
Corollary traversee_murk_1000 m l r :
  mur_k m l <{{A}} [1;0;0;0] *> r -->* l <{{A}} [1;0;0;0] *> [1]^^(3 * m) *> [0;0;0] *> r.
Proof. fol (traversee_murk m l ([0] *> r)). fin. Qed.

Corollary traversee_pont_1000 m l r :
  mur_pont m l <{{A}} [1;0;0;0] *> r -->* l <{{A}} [1;0;0;0] *> [1]^^(3 * m) *> [0;1;1;1;0] *> r.
Proof. fol (traversee_pont m l ([0] *> r)). fin. Qed.

(* F1010.traversee_1010 retrouve par deux traversees de 1110 (le mur de F1010 est l 1110 1110). *)
Corollary traversee_1010_bis l r :
  l <* [0;1;1;1] <* [0;1;1;1] <{{A}} [1;0;0;0] *> r -->* l <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0] *> r.
Proof. fol (traversee_1110 (l <* [0;1;1;1]) ([0] *> r)). fol (traversee_1110 l ([0;1;1;1] *> [0] *> r)). fin. Qed.

(* Puis le mur W = W0 1^n 1 lui-meme est mange (Plongee.plongee_evstep) : le front atteint ce qui est sous W. *)
Theorem plongee_murk_fond W0 n W' : MurK (W0 <* [1]^^n <* [1]) W' ->
  exists ps, W' = mur_de (W0 <* [1]^^n <* [1]) ps /\
  forall r, W' <{{A}} [1;0;0] *> r -->* W0 <{{A}} [1] *> [0]^^(S n) *> [0;0] *> debris ps *> r.
Proof.
  intros H. destruct (plongee_murk _ W' H) as [ps [E Hp]]. exists ps. split; [exact E |].
  intros r. fol Hp. fol (plongee_evstep n W0 ([0;0] *> debris ps *> r)). fin.
Qed.

(* ====================================================================================================
   Seconde partie : la fermeture avec la marque k, avec la forme du ruban droit au debut de plongee
   ==================================================================================================== *)

(* Debut de plongee sur W' avec le ruban droit  1 0 0 0 1^(3j') 0 1^c' 0^(n-4) R  (c' offset) : la forme commune
   des deux fins de niveau de la marque k (DefsK.pont_k_vide, DefsK.fusion_10_k_vide). *)
Definition plongee_queue (W' : side) (n : nat) (R : side) (K : Q * tape) : Prop :=
  exists c' j', offset c' /\ K = W' <{{A}} [1;0;0;0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R.

(* La sortie precise : retour ordinaire (PS0) sur un mur de la grammaire, ou plongee_queue sur un tel mur. *)
Definition sortie_kp (W : side) (c n : nat) (R : side) (K : Q * tape) : Prop :=
  (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PS0 Ls')
  \/ (exists W', MurK W W' /\ plongee_queue W' n R K).

Lemma sortie_kp_mono W W' c n R K : MurK W W' -> sortie_kp W' c n R K -> sortie_kp W c n R K.
Proof.
  intros HW [[W'' [Ls' [j' [k' [HW' H]]]]] | [W'' [HW' H]]].
  - left. exists W'', Ls', j', k'. split; [exact (MurK_trans W W' W'' HW HW') | exact H].
  - right. exists W''. split; [exact (MurK_trans W W' W'' HW HW') | exact H].
Qed.

Lemma sortie_kp_retour W W' c n R Ls' j' : MurK W W' -> PS0 Ls' ->
  sortie_kp W c n R (retour_g W' c Ls' j' n R).
Proof.
  intros HW HL. left. exists W', Ls', j', O. split; [exact HW |]. split; [lia |].
  split; [rewrite Nat.sub_0_r; reflexivity | exact HL].
Qed.

Lemma sortie_kp_vide W W' c n R K : MurK W W' -> plongee_queue W' n R K -> sortie_kp W c n R K.
Proof. intros HW H. right. exists W'. auto. Qed.

(* Marque k >= 2 : la recurrence de FermetureK.fermeture_k_n, avec la sortie precise. Avec k >= 2 le cas
   "bloc vide en tete" est toujours un pont (jamais la fin de niveau de Plongee.v), ce qui rend la forme du ruban
   droit uniforme ; le cas k = 1 est traite a part ci-dessous. *)
Lemma fermeture_kp_n c (Hc : offset c) n R (Hn : 4 <= n) :
  forall N Ls, length Ls < N -> forall W m j, PS0 Ls ->
  exists K, retour_k W (S (S m)) c Ls j n R -->+ K /\ sortie_kp W c n R K.
Proof.
  induction N as [|N IH]; intros Ls Hlen W m j HL; [lia |].
  destruct HL as [HPS | [Z1 [HZ1 E]]].
  - (* Ls dans PM *)
    destruct (tete10_dec Ls) as [[X EX] | Ht].
    + subst Ls. pose proof (PS_10_tail X HPS) as HX.
      destruct X as [|x X'].
      * (* [1; 0] : fusion avec la queue, plongee sur mur_k (S m) W *)
        destruct (fusion_10_k_vide W (S m) c Hc j n R Hn) as [c' [j' [Hc' [_ H]]]].
        eexists. split; [exact H |]. apply (sortie_kp_vide W (mur_k (S m) W)); [apply MurK_k1 |].
        exists c', j'. auto.
      * destruct (PS_cons_inv x X' HX) as [HX' | EX'].
        { (* 1 0 x X' : marque x + 2 devant X' sur mur_k (S m) W, puis recurrence *)
          destruct (IH X' ltac:(cbn in Hlen; lia) (mur_k (S m) W) x j HX') as [K [HK Hs]].
          exists K. split.
          - eapply progress_trans; [apply fusion_10_k_g | exact HK].
          - apply (sortie_kp_mono W (mur_k (S m) W)); [apply MurK_k1 | exact Hs]. }
        { (* [1; 0; x; 0; 0] : fusion, pont, retour ordinaire de liste vide *)
          subst X'. exists (retour_g (mur_pont x (mur_k (S m) W)) c [] j n R). split.
          - eapply progress_trans; [apply fusion_10_k_g | apply pont_k_00].
          - apply sortie_kp_retour; [apply MurK_pont, MurK_k1 | left; exact PS_nil]. }
    + (* pas de "1 0" en tete : un passage *)
      destruct (ps_pas Ls HPS Ht j) as [Ls' [j' [Hp HL']]].
      destruct (passage_k W c Hc (S m) Ls j Ls' j' n R Hp Hn) as [k' [Hk H]].
      exists (retour_g (mur_k (S m) W) c Ls' j' (n - k') R). split; [exact H |].
      left. exists (mur_k (S m) W), Ls', j', k'. split; [apply MurK_k1 |]. split; [exact Hk |].
      split; [reflexivity | exact HL'].
  - (* Ls = 0 :: Z1 avec Z1 dans PM : le pont (k >= 2) *)
    subst Ls. destruct Z1 as [|y Y'].
    + (* [0] : la marque 1 fusionne avec la queue, plongee sur mur_pont m W *)
      destruct (pont_k_vide W m c Hc j n R Hn) as [c' [j' [Hc' [_ H]]]].
      eexists. split; [exact H |]. apply (sortie_kp_vide W (mur_pont m W)); [apply MurK_pont1 |].
      exists c', j'. auto.
    + pose proof (PS_head_nz y Y' HZ1) as Hy. destruct y as [|y']; [lia |].
      destruct (PS_cons_inv (S y') Y' HZ1) as [HY' | EY'].
      { (* 0 (y'+1) Y' : marque y' + 2 devant Y' sur mur_pont m W, puis recurrence *)
        destruct (IH Y' ltac:(cbn in Hlen; lia) (mur_pont m W) y' j HY') as [K [HK Hs]].
        exists K. split.
        - eapply progress_trans; [apply pont_k_bloc | exact HK].
        - apply (sortie_kp_mono W (mur_pont m W)); [apply MurK_pont1 | exact Hs]. }
      { (* [0; y'+1; 0; 0] : pont, second pont, retour ordinaire de liste vide *)
        subst Y'. exists (retour_g (mur_pont y' (mur_pont m W)) c [] j n R). split.
        - eapply progress_trans; [apply pont_k_bloc | apply pont_k_00].
        - apply sortie_kp_retour; [apply MurK_pont, MurK_pont1 | left; exact PS_nil]. }
Qed.

Theorem fermeture_kp W m c (Hc : offset c) Ls j n R : PS0 Ls -> 4 <= n ->
  exists K, retour_k W (S (S m)) c Ls j n R -->+ K /\ sortie_kp W c n R K.
Proof. intros HL Hn. apply (fermeture_kp_n c Hc n R Hn (S (length Ls)) Ls (Nat.lt_succ_diag_r _) W m j HL). Qed.

(* Marque 1, liste dans PM : les quatre cas de tete, dont la fusion qui mene a la marque x + 2 >= 2. *)
Theorem fermeture_pm_kp W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  exists K, retour_g W c Ls j n R -->+ K /\ sortie_kp W c n R K.
Proof.
  intros HPS Hn. rewrite <- (retour_k_1 W c Ls j n R).
  destruct (tete10_dec Ls) as [[X EX] | Ht].
  - subst Ls. pose proof (PS_10_tail X HPS) as HX.
    destruct X as [|x X'].
    + destruct (fusion_10_k_vide W 0 c Hc j n R Hn) as [c' [j' [Hc' [_ H]]]].
      eexists. split; [exact H |]. apply (sortie_kp_vide W (mur_k 0 W)); [apply MurK_k1 |]. exists c', j'. auto.
    + destruct (PS_cons_inv x X' HX) as [HX' | EX'].
      * destruct (fermeture_kp (mur_k 0 W) x c Hc X' j n R HX' Hn) as [K [HK Hs]].
        exists K. split.
        { eapply progress_trans; [apply fusion_10_k_g | exact HK]. }
        { apply (sortie_kp_mono W (mur_k 0 W)); [apply MurK_k1 | exact Hs]. }
      * subst X'. exists (retour_g (mur_pont x (mur_k 0 W)) c [] j n R). split.
        { apply fusion_pont_00. }
        { apply sortie_kp_retour; [apply MurK_pont, MurK_k1 | left; exact PS_nil]. }
  - destruct (ps_pas Ls HPS Ht j) as [Ls' [j' [Hp HL']]].
    destruct (passage_k W c Hc 0 Ls j Ls' j' n R Hp Hn) as [k' [Hk H]].
    exists (retour_g (mur_k 0 W) c Ls' j' (n - k') R). split; [exact H |].
    left. exists (mur_k 0 W), Ls', j', k'. split; [apply MurK_k1 |]. split; [exact Hk |].
    split; [reflexivity | exact HL'].
Qed.

(* ---------- La plongee jusqu'au mur W d'origine ---------- *)

(* Le ruban droit au debut de plongee sur W, apres le front  1 0 0  et les debris  debris ps  : deux formes.
   (a) la marque k a fusionne avec la queue (pont_k_vide, fusion_10_k_vide) :  0 1^(3j') 0 1^c' 0^(n-4) R ;
   (b) fin de niveau par bloc vide (Plongee.fin_niveau_bloc_vide_g) apres un retour ordinaire de liste  0 :: Y  (PS Y)
       sur le mur de la grammaire, k' <= 4 zeros consommes par le passage :  1 1 1 1 1 R'  avec
       blocks Y qz c j' (n - k') R = 0 1 R'. *)
Definition reste_plongee (c n : nat) (R : side) (r0 : side) : Prop :=
  (exists c' j', offset c' /\ r0 = [0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R)
  \/ (exists Y j' k' R', k' <= 4 /\ PS Y /\ blocks Y *> qz c j' (n - k') R = [0;1] *> R' /\ r0 = [1;1;1;1;1] *> R').

(* Debut de plongee sur W lui-meme, debris et reste connus. *)
Definition plongee_W (W : side) (c n : nat) (R : side) (K : Q * tape) : Prop :=
  exists ps r0, K = W <{{A}} [1;0;0] *> debris ps *> r0 /\ reste_plongee c n R r0.

(* D'une sortie precise a la sortie finale : un retour PS0 est un retour PM ou une fin de niveau par bloc vide (qui
   plonge sur le mur de la grammaire) ; chaque plongee traverse les murs de la grammaire jusqu'a W. *)
Lemma sortie_kp_W W c (Hc : offset c) n R K : sortie_kp W c n R K ->
  exists K', K -->* K' /\
    ( (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K' = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ plongee_W W c n R K' ).
Proof.
  intros [[W' [Ls' [j' [k' [HW [Hk [E HL']]]]]]] | [W' [HW [c' [j' [Hc' E]]]]]].
  - subst K. destruct HL' as [HPS | [Z1 [HZ1 EZ]]].
    + exists (retour_g W' c Ls' j' (n - k') R). split; [apply evstep_refl |].
      left. exists W', Ls', j', k'. auto.
    + subst Ls'. destruct (fin_niveau_bloc_vide_g W' c Hc Z1 j' (n - k') R (PS_headok Z1 HZ1)) as [R' [ER Hr]].
      destruct (plongee_murk W W' HW) as [ps [_ Hp]].
      exists (W <{{A}} [1;0;0] *> debris ps *> [1;1;1;1;1] *> R'). split.
      * eapply evstep_trans; [apply progress_evstep, Hr |]. apply (Hp ([1;1;1;1;1] *> R')).
      * right. exists ps, ([1;1;1;1;1] *> R'). split; [reflexivity |].
        right. exists Z1, j', k', R'. auto.
  - subst K. destruct (plongee_murk W W' HW) as [ps [_ Hp]].
    exists (W <{{A}} [1;0;0] *> debris ps *> [0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R). split.
    + apply (Hp ([0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R)).
    + right. exists ps, ([0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R). split; [reflexivity |].
      left. exists c', j'. auto.
Qed.

(* Theoreme final de la session 3 : depuis tout retour au mur ordinaire de liste dans PM (offset c, n >= 4), la
   machine atteint sans s'arreter un retour au mur ordinaire de liste dans PM sur un mur de la grammaire, ou un debut
   de plongee sur W lui-meme, le ruban droit etant  1 0 0 (debris ps) r0  avec r0 de l'une des deux formes
   reste_plongee. Les murs marques (110, 1110) ont ete traverses : Plongee.plongee peut prendre le relais sur W. *)
Theorem fermeture_pm_W W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  exists K, retour_g W c Ls j n R -->+ K /\
    ( (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ plongee_W W c n R K ).
Proof.
  intros HL Hn. destruct (fermeture_pm_kp W c Hc Ls j n R HL Hn) as [K [HK Hs]].
  destruct (sortie_kp_W W c Hc n R K Hs) as [K' [HK' Hres]].
  exists K'. split; [eapply progress_evstep_trans; [exact HK | exact HK'] | exact Hres].
Qed.

(* Forme developpee de la plongee : la tete est en A sur le sommet de W avec un 1 a sa droite (plongee_depuis W),
   et le ruban droit est explicite. *)
Corollary fermeture_pm_W_plongee W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  exists K, retour_g W c Ls j n R -->+ K /\
    ( (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ (plongee_depuis W K /\ plongee_W W c n R K) ).
Proof.
  intros HL Hn. destruct (fermeture_pm_W W c Hc Ls j n R HL Hn) as [K [HK Hres]].
  exists K. split; [exact HK |]. destruct Hres as [H | [ps [r0 [E Hr]]]]; [left; exact H | right].
  split; [subst K; eexists; reflexivity | exists ps, r0; auto].
Qed.

(* Puis le mur W = W0 1^n0 1 est mange en entier : le front atteint ce qui est sous W. *)
Corollary fermeture_pm_W_fond W0 n0 c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  exists K, retour_g (W0 <* [1]^^n0 <* [1]) c Ls j n R -->+ K /\
    ( (exists W' Ls' j' k', MurK (W0 <* [1]^^n0 <* [1]) W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ (exists ps r0, K = W0 <{{A}} [1] *> [0]^^(S n0) *> [0;0] *> debris ps *> r0 /\ reste_plongee c n R r0) ).
Proof.
  intros HL Hn. destruct (fermeture_pm_W (W0 <* [1]^^n0 <* [1]) c Hc Ls j n R HL Hn) as [K [HK Hres]].
  destruct Hres as [H | [ps [r0 [E Hr]]]].
  - exists K. auto.
  - subst K. eexists. split.
    + eapply progress_evstep_trans; [exact HK |]. apply (plongee_evstep n0 W0 ([0;0] *> debris ps *> r0)).
    + right. exists ps, r0. auto.
Qed.

(* ---------- Les onze configurations de Table11.v ---------- *)

(* Depuis chacune des onze configurations : un retour ordinaire de liste dans PM sur un mur de la grammaire, ou un
   debut de plongee sur W lui-meme avec debris et reste connus (Table11.v montre par calcul direct que c'est toujours
   la seconde issue, apres une a trois etapes ; ici on n'enchaine qu'une etape). *)
Theorem table11_W W c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists K, retour_g W c Ls O n R -->+ K /\
    ( (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ plongee_W W c n R K ).
Proof.
  intros Hin Hn. assert (Hc : offset c).
  { unfold table11 in Hin. cbn in Hin. unfold offset.
    repeat match goal with
    | H : (_, _) = (_, _) \/ _ |- _ => destruct H as [E | H]; [injection E as Ec _; subst c; auto |]
    | H : False |- _ => contradiction
    end. }
  destruct (table11_PS c Ls Hin) as [HPS | [x [Y' [E HY']]]].
  - exact (fermeture_pm_W W c Hc Ls O n R HPS Hn).
  - subst Ls. rewrite <- (retour_k_1 W c _ O n R).
    exists (retour_g (mur_pont x (mur_k 0 W)) c Y' O n R). split; [apply fusion_pont_00 |].
    left. exists (mur_pont x (mur_k 0 W)), Y', O, O. split; [apply MurK_pont, MurK_k1 |]. split; [lia |].
    split; [rewrite Nat.sub_0_r; reflexivity | exact HY'].
Qed.

(* ---------- Les onze configurations : la forme de Table11.v (debut de plongee sur W) par les mecanismes ----------
   Table11.v l'obtient par calcul direct (execute, 207 a 337 pas). Ici chaque configuration est un enchainement de
   fusion, de ponts, puis soit la fusion de la marque avec la queue (liste [0], pont_k_vide), soit un passage dont le
   resultat commence par un bloc vide (fin de niveau Plongee.fin_niveau_bloc_vide_g) ; dans les deux cas la plongee
   traverse ensuite les murs de la grammaire jusqu'a W (plongee_murk). *)

(* Fin de niveau par bloc vide sur un mur de la grammaire, puis traversee jusqu'a W. *)
Lemma fin_bloc_vide_W W W' c (Hc : offset c) Y j n' R : MurK W W' -> headok Y ->
  exists K, retour_g W' c (O :: Y) j n' R -->+ K /\ plongee_depuis W K.
Proof.
  intros HW HY. destruct (fin_niveau_bloc_vide_g W' c Hc Y j n' R HY) as [R' [_ Hr]].
  destruct (plongee_murk W W' HW) as [ps [_ Hp]].
  exists (W <{{A}} [1;0;0] *> debris ps *> [1;1;1;1;1] *> R'). split.
  - eapply progress_evstep_trans; [exact Hr | apply (Hp ([1;1;1;1;1] *> R'))].
  - eexists. reflexivity.
Qed.

(* Un passage dont le resultat commence par un bloc vide, puis la fin de niveau et la traversee. *)
Lemma passage_vide_W W W' m c (Hc : offset c) Ls j Y j' n R : MurK W W' -> pas Ls j (O :: Y) j' -> headok Y ->
  4 <= n -> exists K, retour_k W' (S m) c Ls j n R -->+ K /\ plongee_depuis W K.
Proof.
  intros HW Hp HY Hn. destruct (passage_k W' c Hc m Ls j (O :: Y) j' n R Hp Hn) as [k' [_ H]].
  destruct (fin_bloc_vide_W W (mur_k m W') c Hc Y j' (n - k') R (MurK_k W W' m HW) HY) as [K [HK Hpl]].
  exists K. split; [eapply progress_trans; [exact H | exact HK] | exact Hpl].
Qed.

(* La marque k >= 2 devant la liste [0] : fusion avec la queue, plongee sur mur_pont, traversee. *)
Lemma pont_vide_W W W' m c (Hc : offset c) j n R : MurK W W' -> 4 <= n ->
  exists K, retour_k W' (S (S m)) c [O] j n R -->+ K /\ plongee_depuis W K.
Proof.
  intros HW Hn. destruct (pont_k_vide W' m c Hc j n R Hn) as [c' [j' [_ [_ H]]]].
  destruct (plongee_murk W (mur_pont m W') (MurK_pont W W' m HW)) as [ps [_ Hp]].
  eexists. split.
  - eapply progress_evstep_trans; [exact H |].
    apply (Hp ([0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R)).
  - eexists. reflexivity.
Qed.

Ltac off := unfold offset; auto.

(* 1. [1;0;2;0] c = 6 : fusion (marque 4 devant [0]), puis pont_k_vide. *)
Theorem t1020_6_W W n R : 4 <= n ->
  exists K, retour_g W 6 [1%nat; O; 2; O] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn. destruct (pont_vide_W W (mur_k 0 W) 2 6 ltac:(off) O n R (MurK_k1 W 0) Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O] O n R) | exact HK].
Qed.

(* 2. [1;0;2;0;0] c = 6 : fusion, pont_k_00 (liste vide), passage A ([] -> [0]), fin de niveau. *)
Theorem t10200_6_W W n R : 4 <= n ->
  exists K, retour_g W 6 [1%nat; O; 2; O; O] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 2 (mur_k 0 W)) 0 6 ltac:(off) [] O [] O n R
              (MurK_pont _ _ 2 (MurK_k1 W 0)) (pas_A [] O (Forall_nil _)) I Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O; O] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 6 [] O n R) |].
  rewrite <- retour_k_1. exact HK.
Qed.

(* 3 a 5. [1;0;2;0;0;2;0;x] : fusion, pont_k_00 (liste [2;0;x]), passage B ([2;0;x] -> [0;1;x+1;0]), fin de niveau. *)
Theorem t10200201_6_W W n R : 4 <= n ->
  exists K, retour_g W 6 [1%nat; O; 2; O; O; 2; O; 1%nat] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 2 (mur_k 0 W)) 0 6 ltac:(off) [2; O; 1%nat] O [1%nat; 2; O] O n R
              (MurK_pont _ _ 2 (MurK_k1 W 0))
              (pas_B [] 0 [1%nat] O [2; O] O (Forall_nil _) (pas_A [2] O (nz_single 2 ltac:(lia))))
              ltac:(cbn; lia) Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O; O; 2; O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 6 [2; O; 1%nat] O n R) |].
  rewrite <- retour_k_1. exact HK.
Qed.

Theorem t10200202_7_W W n R : 4 <= n ->
  exists K, retour_g W 7 [1%nat; O; 2; O; O; 2; O; 2] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 2 (mur_k 0 W)) 0 7 ltac:(off) [2; O; 2] O [1%nat; 3; O] O n R
              (MurK_pont _ _ 2 (MurK_k1 W 0))
              (pas_B [] 0 [2] O [3; O] O (Forall_nil _) (pas_A [3] O (nz_single 3 ltac:(lia))))
              ltac:(cbn; lia) Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 7 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 7 2 [O; O; 2; O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 7 [2; O; 2] O n R) |].
  rewrite <- retour_k_1. exact HK.
Qed.

Theorem t10200204_2_W W n R : 4 <= n ->
  exists K, retour_g W 2 [1%nat; O; 2; O; O; 2; O; 4] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 2 (mur_k 0 W)) 0 2 ltac:(off) [2; O; 4] O [1%nat; 5; O] O n R
              (MurK_pont _ _ 2 (MurK_k1 W 0))
              (pas_B [] 0 [4] O [5; O] O (Forall_nil _) (pas_A [5] O (nz_single 5 ltac:(lia))))
              ltac:(cbn; lia) Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 2 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 2 2 [O; O; 2; O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_00 (mur_k 0 W) 2 2 [2; O; 4] O n R) |].
  rewrite <- retour_k_1. exact HK.
Qed.

(* 6 a 8. [1;0;2;0;2;0;x] : fusion (marque 4), pont (marque 3 devant [0;x]), pont (marque x+2 devant []),
   passage A ([] -> [0]) avec la marque x+2, fin de niveau. *)
Theorem t1020201_6_W W n R : 4 <= n ->
  exists K, retour_g W 6 [1%nat; O; 2; O; 2; O; 1%nat] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 1 (mur_pont 2 (mur_k 0 W))) 1 6 ltac:(off) [] O [] O n R
              (MurK_pont _ _ 1 (MurK_pont _ _ 2 (MurK_k1 W 0))) (pas_A [] O (Forall_nil _)) I Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 2 [O; 2; O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 2 6 1 [O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_pont 2 (mur_k 0 W)) 1 6 0 [] O n R) |].
  exact HK.
Qed.

Theorem t1020202_7_W W n R : 4 <= n ->
  exists K, retour_g W 7 [1%nat; O; 2; O; 2; O; 2] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 1 (mur_pont 2 (mur_k 0 W))) 2 7 ltac:(off) [] O [] O n R
              (MurK_pont _ _ 1 (MurK_pont _ _ 2 (MurK_k1 W 0))) (pas_A [] O (Forall_nil _)) I Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 7 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 7 2 [O; 2; O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 2 7 1 [O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_pont 2 (mur_k 0 W)) 1 7 1 [] O n R) |].
  exact HK.
Qed.

Theorem t1020204_2_W W n R : 4 <= n ->
  exists K, retour_g W 2 [1%nat; O; 2; O; 2; O; 4] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 1 (mur_pont 2 (mur_k 0 W))) 4 2 ltac:(off) [] O [] O n R
              (MurK_pont _ _ 1 (MurK_pont _ _ 2 (MurK_k1 W 0))) (pas_A [] O (Forall_nil _)) I Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 2 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 2 2 [O; 2; O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 2 2 1 [O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_pont 2 (mur_k 0 W)) 1 2 3 [] O n R) |].
  exact HK.
Qed.

(* 9 a 11. [1;0;4;0;x] : fusion (marque 6 devant [0;x]), pont (marque x+2 devant []), passage A, fin de niveau. *)
Theorem t10401_6_W W n R : 4 <= n ->
  exists K, retour_g W 6 [1%nat; O; 4; O; 1%nat] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 4 (mur_k 0 W)) 1 6 ltac:(off) [] O [] O n R
              (MurK_pont _ _ 4 (MurK_k1 W 0)) (pas_A [] O (Forall_nil _)) I Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 6 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 6 4 [O; 1%nat] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 4 6 0 [] O n R) |].
  exact HK.
Qed.

Theorem t10402_7_W W n R : 4 <= n ->
  exists K, retour_g W 7 [1%nat; O; 4; O; 2] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 4 (mur_k 0 W)) 2 7 ltac:(off) [] O [] O n R
              (MurK_pont _ _ 4 (MurK_k1 W 0)) (pas_A [] O (Forall_nil _)) I Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 7 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 7 4 [O; 2] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 4 7 1 [] O n R) |].
  exact HK.
Qed.

Theorem t10404_2_W W n R : 4 <= n ->
  exists K, retour_g W 2 [1%nat; O; 4; O; 4] O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hn.
  destruct (passage_vide_W W (mur_pont 4 (mur_k 0 W)) 4 2 ltac:(off) [] O [] O n R
              (MurK_pont _ _ 4 (MurK_k1 W 0)) (pas_A [] O (Forall_nil _)) I Hn) as [K [HK Hpl]].
  exists K. split; [| exact Hpl]. rewrite <- (retour_k_1 W 2 _ O n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 2 4 [O; 4] O n R) |].
  eapply progress_trans; [apply (pont_k_bloc (mur_k 0 W) 4 2 3 [] O n R) |].
  exact HK.
Qed.

(* L'enonce groupe, dans la forme de Table11.table11_plongee, prouve par les mecanismes et non par calcul direct. *)
Theorem table11_plongee_W W c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists K, retour_g W c Ls O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hin Hn. unfold table11 in Hin. cbn in Hin.
  repeat match goal with
  | H : (_, _) = (_, _) \/ _ |- _ => destruct H as [E | H]; [injection E as Ec El; subst c Ls |]
  | H : False |- _ => contradiction
  end.
  - exact (t1020_6_W W n R Hn).
  - exact (t10200_6_W W n R Hn).
  - exact (t10200201_6_W W n R Hn).
  - exact (t10200202_7_W W n R Hn).
  - exact (t10200204_2_W W n R Hn).
  - exact (t1020201_6_W W n R Hn).
  - exact (t1020202_7_W W n R Hn).
  - exact (t1020204_2_W W n R Hn).
  - exact (t10401_6_W W n R Hn).
  - exact (t10402_7_W W n R Hn).
  - exact (t10404_2_W W n R Hn).
Qed.
