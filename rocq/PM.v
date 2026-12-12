(* Machine 2 : la famille "presque dans le moule" (PM, carte F18) et sa fermeture en un passage.

   Definition (bb6/retour/FAMILLE.md, section Revision ; bb6/retour/fermeture_pm.py, resserre) :
   marque 1, liste sans bloc vide en tete, qui respecte les interdits (jamais "1 0 0", jamais "0 0 0",
   deux blocs vides consecutifs seulement en toute fin de liste et precedes d'un chiffre >= 2) ;
   tout autre ecart au moule est permis ; la queue j est libre ; c dans {6, 7, 2}.

   Forme inductive (comme SM / Rest dans Moule.v, sans les conditions sur j ni l'interdit "1 0") :
     PS Z :  Z = P ++ R, P sans bloc vide, R un reste ; si R <> [] alors P <> [] (pas de bloc vide en tete)
          ou Z = P ++ [a; 0; 0] avec a >= 2 (les deux blocs vides finaux) ;
     PR R :  R = [] ou R = 0 :: Z avec PS Z (un bloc vide, puis rien ou un chiffre >= 1).
   On montre que toute liste du moule est dans PM (Moule_PS), que la famille est fermee en un passage
   par la relation [pas] sauf pour les listes qui commencent par "1 0" (ps_pas, fermeture_pm_listes),
   et le theoreme de machine correspondant (fermeture_pm_g) : depuis tout retour au mur dont la liste
   est dans PM, la machine atteint sans s'arreter un retour au mur (mur grandi de 3) dont la liste est
   dans PM, ou un debut de plongee, sauf si la liste commence par "1 0" (E1 ou carte F19). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule Plongee Niveau.

(* ---------- La famille PM (partie "listes") ---------- *)
Inductive PR : list nat -> Prop :=
| PR_nil : PR []
| PR_sub : forall Z, PS Z -> PR (O :: Z)
with PS : list nat -> Prop :=
| PS_intro : forall P R, nz P -> PR R -> (R <> [] -> P <> []) -> PS (P ++ R)
| PS_zz : forall P a, nz P -> 2 <= a -> PS (P ++ [a; O; O]).

(* La famille au retour au mur : la queue j est libre. *)
Definition PM (Ls : list nat) (j : nat) : Prop := PS Ls.

(* Resultat brut d'un passage : dans PM, ou un bloc vide suivi d'une liste de PM (debut de plongee). *)
Definition PS0 (Z : list nat) : Prop := PS Z \/ exists Z1, PS Z1 /\ Z = O :: Z1.

(* Les listes sans regle au niveau superieur : "1 0" en tete (E1 "1 0 1 Z" comprise). *)
Definition tete10 (Z : list nat) : Prop := exists X, Z = 1%nat :: O :: X.

(* ---------- Petits lemmes ---------- *)

Lemma nz_single x : 1%nat <= x -> nz [x].
Proof. intros H. apply nz_cons. split; [exact H | constructor]. Qed.

Lemma PS_nil : PS [].
Proof. apply (PS_intro [] []); [constructor | constructor | intros H; contradiction]. Qed.

Lemma PS_nz P : nz P -> PS P.
Proof.
  intros H. rewrite <- (app_nil_r P). apply PS_intro; [exact H | constructor | intros H'; contradiction].
Qed.

(* Jamais de bloc vide en tete. *)
Lemma PS_head_nz b Y : PS (b :: Y) -> 1%nat <= b.
Proof.
  intros H. inversion H as [P R HP HR Hc E | P a HP Ha E].
  - destruct P as [|p P0].
    + cbn in E. subst R. exfalso. apply (Hc ltac:(discriminate)). reflexivity.
    + cbn in E. injection E as E1 _. subst p. apply nz_cons in HP. tauto.
  - destruct P as [|p P0].
    + cbn in E. injection E as E1 _. lia.
    + cbn in E. injection E as E1 _. subst p. apply nz_cons in HP. tauto.
Qed.

Lemma PS_headok Y : PS Y -> headok Y.
Proof. intros H. destruct Y as [|b Y]; cbn; [exact I | apply (PS_head_nz b Y H)]. Qed.

(* Un chiffre >= 1 devant une liste de PM. *)
Lemma PS_cons c Z : 1%nat <= c -> PS Z -> PS (c :: Z).
Proof.
  intros Hc H. inversion H as [P R HP HR Hcd E | P a HP Ha E]; subst Z.
  - rewrite app_comm_cons. apply PS_intro; [apply nz_cons; auto | exact HR | discriminate].
  - rewrite app_comm_cons. apply PS_zz; [apply nz_cons; auto | exact Ha].
Qed.

(* Un chiffre >= 1 devant un resultat brut. *)
Lemma PS_cons0 c Z : 1%nat <= c -> PS0 Z -> PS (c :: Z).
Proof.
  intros Hc [H | [Z1 [HZ1 E]]].
  - apply PS_cons; assumption.
  - subst Z. change (c :: O :: Z1) with ([c] ++ O :: Z1).
    apply PS_intro; [apply nz_single, Hc | apply PR_sub, HZ1 | discriminate].
Qed.

Lemma PS0_app P Z : nz P -> PS0 Z -> PS0 (P ++ Z).
Proof.
  induction P as [|p P0 IH]; intros HP HZ; [exact HZ |].
  apply nz_cons in HP as [Hp HP0]. left. cbn. apply PS_cons0; [exact Hp | apply IH; assumption].
Qed.

(* Remplacer le premier chiffre par un chiffre >= 2 (c'est ce que fait [bump], et la regle C). *)
Lemma PS_head b Y c : PS (b :: Y) -> 2 <= c -> PS (c :: Y).
Proof.
  intros H Hc. inversion H as [P R HP HR Hcd E | P a HP Ha E].
  - destruct P as [|p P0].
    + cbn in E. subst R. exfalso. apply (Hcd ltac:(discriminate)). reflexivity.
    + cbn in E. injection E as E1 E2. subst Y. apply nz_cons in HP as [_ HP0].
      rewrite app_comm_cons. apply PS_intro; [apply nz_cons; split; [lia | exact HP0] | exact HR | discriminate].
  - destruct P as [|p P0].
    + cbn in E. injection E as E1 E2. subst Y. apply (PS_zz (@nil nat) c); [constructor | exact Hc].
    + cbn in E. injection E as E1 E2. subst Y. apply nz_cons in HP as [_ HP0].
      rewrite app_comm_cons. apply PS_zz; [apply nz_cons; split; [lia | exact HP0] | exact Ha].
Qed.

(* Resultat de la regle A : P j T0. *)
Lemma PS_A P j : nz P -> PS0 (P ++ [j]).
Proof.
  intros HP. destruct j as [|j].
  - destruct P as [|p P0].
    + right. exists (@nil nat). split; [exact PS_nil | reflexivity].
    + left. apply PS_intro; [exact HP | apply PR_sub, PS_nil | discriminate].
  - left. apply PS_nz. apply nz_app. split; [exact HP | apply nz_single; lia].
Qed.

Lemma tete10_dec Z : tete10 Z \/ ~ tete10 Z.
Proof.
  destruct Z as [|a [|b X]]; try (right; intros [X' E]; discriminate).
  destruct (Nat.eq_dec a 1%nat) as [Ea | Ea]; destruct (Nat.eq_dec b O) as [Eb | Eb].
  - left. subst. exists X. reflexivity.
  - right. intros [X' E]. injection E as _ E2 _. auto.
  - right. intros [X' E]. injection E as E1 _ _. auto.
  - right. intros [X' E]. injection E as E1 _ _. auto.
Qed.

(* ---------- Le moule est inclus dans la famille ---------- *)

Lemma SM_PS j Z : SM j Z -> PS Z.
Proof.
  revert Z. apply (SM_mut j (fun R => PR R) (fun Z => PS Z)).
  - constructor.
  - intros _. apply PR_sub, PS_nil.
  - intros Z _ IH. apply PR_sub. apply PS_cons; [lia | exact IH].
  - intros P R HP HR IHR Hc. apply PS_intro; [exact HP | exact IHR |]. intros H. apply (proj1 (Hc H)).
Qed.

Theorem Moule_PS Ls j : Moule Ls j -> PS Ls.
Proof.
  intros [_ [_ [HS | [Z [HZ E]]]]].
  - apply (SM_PS j), HS.
  - subst Ls. change (1%nat :: O :: 1%nat :: Z) with ([1%nat] ++ O :: 1%nat :: Z).
    apply PS_intro; [apply nz_single; lia | | discriminate].
    apply PR_sub. apply PS_cons; [lia | apply (SM_PS j), HZ].
Qed.

(* ---------- Fermeture combinatoire en un passage ----------
   Toute liste de PM qui ne commence pas par "1 0" a un passage (regles A, B generale, C0, C1) dont le
   resultat est dans PM ou commence par un bloc vide suivi d'une liste de PM.
   Recurrence forte sur la longueur : la regle B generale appelle le sous-passage sur bump Z1 j, qui
   est plus court et dont le premier chiffre est >= 2 (donc jamais "1 0" en tete). *)
Lemma ps_pas_n : forall n Z, length Z < n -> PS Z -> ~ tete10 Z ->
  forall j, exists Z' j', pas Z j Z' j' /\ PS0 Z'.
Proof.
  induction n as [|n IH]; intros Z Hlen HZ Ht j; [lia |].
  inversion HZ as [P R HP HR Hc E | P a HP Ha E]; subst Z.
  - destruct HR as [| Z1 HZ1].
    + (* R = [] : regle A *)
      rewrite app_nil_r in *. exists (P ++ [j]), O. split; [apply pas_A, HP | apply PS_A, HP].
    + (* R = 0 :: Z1 : regle B generale ou C selon le chiffre devant le bloc vide *)
      assert (Hne : P <> []) by (apply Hc; discriminate).
      destruct (last_digit P Hne) as [P' [m EP]]. subst P.
      apply nz_last in HP as [HP' Hm].
      destruct m as [|[|m0]]; [lia | |].
      * (* m = 1 : regle C, il faut un chiffre a >= 1 devant *)
        assert (Hne' : P' <> []).
        { intros E'. subst P'. apply Ht. exists Z1. reflexivity. }
        destruct (last_digit P' Hne') as [P'' [a EP']]. subst P'.
        apply nz_last in HP' as [HP'' Ha]. destruct a as [|a0]; [lia |].
        destruct Z1 as [|b Y].
        { (* C0 : fin de liste *)
          exists P'', (S a0 + 1 + j). split.
          - repeat rewrite <- app_assoc. apply (pas_C0 P'' a0 j HP'').
          - left. apply PS_nz, HP''. }
        { (* C1 : un chiffre b >= 1 derriere *)
          pose proof (PS_head_nz b Y HZ1) as Hb. destruct b as [|b0]; [lia |].
          exists (P'' ++ (S a0 + 1 + S b0) :: Y), j. split.
          - repeat rewrite <- app_assoc. apply (pas_C1 P'' a0 b0 Y j HP'').
          - apply PS0_app; [exact HP'' |]. left. apply (PS_head (S b0) Y); [exact HZ1 | lia]. }
      * (* m = m0 + 2 : regle B generale, sous-passage sur bump Z1 j *)
        assert (Hsub : exists Z' j', pas (fst (bump Z1 j)) (snd (bump Z1 j)) Z' j' /\ PS0 Z').
        { apply IH.
          - rewrite length_app in Hlen. cbn in Hlen. rewrite length_app in Hlen. cbn in Hlen.
            destruct Z1 as [|b Y]; cbn in Hlen |- *; lia.
          - destruct Z1 as [|b Y]; cbn; [exact PS_nil |].
            pose proof (PS_head_nz b Y HZ1). apply (PS_head b Y); [exact HZ1 | lia].
          - destruct Z1 as [|b Y]; cbn; intros [X E]; [discriminate |].
            injection E as E1 _. pose proof (PS_head_nz b Y HZ1). lia. }
        destruct Hsub as [Z' [j' [Hp HZ']]].
        exists (P' ++ m0 :: 1%nat :: Z'), j'. split.
        { repeat rewrite <- app_assoc. apply (pas_B P' m0 Z1 j Z' j' HP' Hp). }
        { apply PS0_app; [exact HP' |].
          assert (H1 : PS (1%nat :: Z')) by (apply PS_cons0; [lia | exact HZ']).
          destruct m0 as [|m0].
          - right. exists (1%nat :: Z'). auto.
          - left. apply PS_cons; [lia | exact H1]. }
  - (* P ++ [a; 0; 0], a >= 2 : regle B generale avec X = [0], sous-passage A sur [1] *)
    destruct a as [|[|a0]]; [lia | lia |].
    exists (P ++ a0 :: 1%nat :: [1%nat; j]), O. split.
    + apply (pas_B P a0 [O] j [1%nat; j] O HP). cbn. apply (pas_A [1%nat] j). apply nz_single. lia.
    + apply PS0_app; [exact HP |].
      assert (H1 : PS (1%nat :: [1%nat; j])).
      { apply PS_cons0; [lia |]. apply (PS_A [1%nat] j). apply nz_single. lia. }
      destruct a0 as [|a0].
      * right. exists (1%nat :: [1%nat; j]). auto.
      * left. apply PS_cons; [lia | exact H1].
Qed.

Lemma ps_pas Z : PS Z -> ~ tete10 Z ->
  forall j, exists Z' j', pas Z j Z' j' /\ PS0 Z'.
Proof. intros HZ Ht j. apply (ps_pas_n (S (length Z)) Z); auto. Qed.

(* Fermeture combinatoire de la famille : "1 0" en tete, ou un passage dont le resultat est dans PM
   ou commence par un bloc vide suivi d'une liste de PM. *)
Theorem fermeture_pm_listes Ls j : PM Ls j ->
  tete10 Ls \/
  exists Ls' j', pas Ls j Ls' j' /\ (PM Ls' j' \/ exists Y, Ls' = O :: Y /\ PM Y j').
Proof.
  intros HL. destruct (tete10_dec Ls) as [Ht | Ht]; [left; exact Ht |]. right.
  destruct (ps_pas Ls HL Ht j) as [Ls' [j' [Hp [HPS | [Y [HY E]]]]]].
  - exists Ls', j'. auto.
  - exists Ls', j'. split; [exact Hp |]. right. exists Y. auto.
Qed.

(* ---------- Le theoreme de machine (carte F18) ----------
   Depuis tout retour au mur (contexte droit explicite, n >= 4 zeros) dont la liste est dans PM et ne
   commence pas par "1 0" : en un passage (k <= 4 zeros consommes, le mur grandit de 3), la machine
   atteint sans s'arreter un retour au mur dont la liste est dans PM, ou un debut de plongee sur le mur
   grandi. Les listes "1 0 X" sont renvoyees telles quelles (E1 si X = 1 Z, sinon carte F19). *)
Theorem fermeture_pm_g W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  tete10 Ls \/
  exists k K, k <= 4 /\ retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j', K = retour_g (W <* [1;1;1]) c Ls' j' (n - k) R /\ PM Ls' j')
    \/ plongee_depuis (W <* [1;1;1]) K ).
Proof.
  intros HL Hn. destruct (tete10_dec Ls) as [Ht | Ht]; [left; exact Ht |]. right.
  destruct (ps_pas Ls HL Ht j) as [Ls' [j' [Hp HZ']]].
  destruct (passage_g W c Hc Ls j Ls' j' n R Hp Hn) as [k [Hk Hpass]].
  exists k. destruct HZ' as [HPS | [Y [HY E]]].
  - exists (retour_g (W <* [1;1;1]) c Ls' j' (n - k) R). split; [exact Hk |]. split; [exact Hpass |].
    left. exists Ls', j'. auto.
  - subst Ls'.
    destruct (fin_niveau_bloc_vide_g (W <* [1;1;1]) c Hc Y j' (n - k) R (PS_headok Y HY)) as [R' [_ Hr]].
    exists (W <* [1;1;1] <{{A}} [1] *> [0;0;1;1;1;1;1] *> R'). split; [exact Hk |]. split.
    + eapply progress_trans; [exact Hpass |].
      replace ([1] *> [0;0;1;1;1;1;1] *> R') with ([1;0;0;1;1;1;1] *> [1] *> R') by reflexivity.
      exact Hr.
    + right. exists ([0;0;1;1;1;1;1] *> R'). reflexivity.
Qed.

(* Le cas const 0. *)
Corollary fermeture_pm W c (Hc : offset c) Ls j : PM Ls j ->
  tete10 Ls \/
  exists K, retour W c Ls j -->+ K /\
    ( (exists Ls' j', K = retour (W <* [1;1;1]) c Ls' j' /\ PM Ls' j')
    \/ plongee_depuis (W <* [1;1;1]) K ).
Proof.
  intros HL. destruct (fermeture_pm_g W c Hc Ls j 4 (const 0) HL (le_n 4)) as [Ht | [k [K [_ [HK Hres]]]]].
  - left. exact Ht.
  - right. rewrite retour_g_const_any in HK. exists K. split; [exact HK |].
    destruct Hres as [[Ls' [j' [E HM']]] | Hpl].
    + left. exists Ls', j'. rewrite retour_g_const_any in E. auto.
    + right. exact Hpl.
Qed.

(* ---------- Les listes "1 0 X" de la famille : trois formes ----------
   E1 proprement dite (1 0 1 Z avec Z sans bloc vide en tete : E1_g s'applique), E1 avec un bloc vide
   derriere (1 0 1 0 Z1 : non couverte, voir carte F5), et "1 0" suivi de rien ou d'un chiffre >= 2
   (carte F19 ; un bloc vide derriere "1 0" est exclu par la famille : jamais "1 0 0"). *)
Lemma tete10_cas X : PS (1%nat :: O :: X) ->
  (exists Z, X = 1%nat :: Z /\ headok Z) \/
  (exists Z1, X = 1%nat :: O :: Z1 /\ PS Z1) \/
  (X = [] \/ exists b Y, X = b :: Y /\ 2 <= b).
Proof.
  intros H.
  assert (HX : PS X).
  { inversion H as [P R HP HR Hc E | P a HP Ha E].
    - destruct P as [|p [|q P0]].
      + cbn in E. subst R. inversion HR; subst; discriminate.
      + cbn in E. injection E as _ E2. subst R. inversion HR; subst; assumption.
      + cbn in E. injection E as _ E2 _. subst q. apply nz_cons in HP as [_ HP]. apply nz_cons in HP as [Hq _]. lia.
    - destruct P as [|p [|q P0]].
      + cbn in E. injection E as E1 _. lia.
      + cbn in E. injection E as _ E2 _. lia.
      + cbn in E. injection E as _ E2 _. subst q. apply nz_cons in HP as [_ HP]. apply nz_cons in HP as [Hq _]. lia. }
  destruct X as [|b Y].
  - right. right. left. reflexivity.
  - pose proof (PS_head_nz b Y HX) as Hb.
    destruct b as [|[|b0]]; [lia | |].
    + destruct Y as [|y Y'].
      * left. exists (@nil nat). split; [reflexivity | exact I].
      * destruct y as [|y].
        { right. left. exists Y'. split; [reflexivity |].
          inversion HX as [P R HP HR Hc E | P a HP Ha E].
          - destruct P as [|p [|q P0]].
            + cbn in E. subst R. inversion HR; subst; discriminate.
            + cbn in E. injection E as _ E2. subst R. inversion HR; subst; assumption.
            + cbn in E. injection E as _ E2 _. subst q. apply nz_cons in HP as [_ HP]. apply nz_cons in HP as [Hq _]. lia.
          - destruct P as [|p [|q P0]].
            + cbn in E. injection E as E1 _. lia.
            + cbn in E. injection E as _ E2 _. lia.
            + cbn in E. injection E as _ E2 _. subst q. apply nz_cons in HP as [_ HP]. apply nz_cons in HP as [Hq _]. lia. }
        { left. exists (S y :: Y'). split; [reflexivity | cbn; lia]. }
    + right. right. right. exists (S (S b0)), Y. split; [reflexivity | lia].
Qed.
