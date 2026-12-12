(* Machine 2 : le moule M (bb6/moule2.py, dans_moule) comme definition inductive, et sa fermeture
   combinatoire sous la relation de passage [pas] (partie "listes", sans la machine). *)
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs.

(* ---------- Le moule ----------
   Une sous-liste = un prefixe P de chiffres >= 1, puis un reste R :
     rien ; ou un bloc vide final (queue T0 obligatoire) ; ou "0 1 Z" avec Z elle-meme une sous-liste.
   Conditions de tete (quand R n'est pas vide) : pas de bloc vide en tete (P <> []) et pas de "1 0" en tete
   (P <> [1]). *)
Inductive Rest (j : nat) : list nat -> Prop :=
| R_nil : Rest j []
| R_zero : j = O -> Rest j [O]
| R_sub : forall Z, SM j Z -> Rest j (O :: 1%nat :: Z)
with SM (j : nat) : list nat -> Prop :=
| SM_intro : forall P R, nz P -> Rest j R -> (R <> [] -> P <> [] /\ P <> [1%nat]) -> SM j (P ++ R).

Scheme Rest_mut := Minimality for Rest Sort Prop
  with SM_mut := Minimality for SM Sort Prop.

(* Sous-liste faible : sans les conditions de tete (resultat brut d'un sous-passage). *)
Definition SM0 (j : nat) (Z : list nat) : Prop :=
  exists P R, nz P /\ Rest j R /\ Z = P ++ R.

(* Le moule au niveau superieur : queue j <> 1, la liste [1] seule avec T0 exclue, et "1 0" en tete
   seulement sous la forme E1 "1 0 1 Z". *)
Definition Moule (Ls : list nat) (j : nat) : Prop :=
  j <> 1%nat /\ ~ (Ls = [1%nat] /\ j = O) /\
  (SM j Ls \/ exists Z, SM j Z /\ Ls = 1%nat :: O :: 1%nat :: Z).

(* ---------- Petits lemmes ---------- *)

Lemma SM_SM0 j Z : SM j Z -> SM0 j Z.
Proof. intros H. inversion H; subst. exists P, R. auto. Qed.

Lemma SM0_cons j c Z : 1%nat <= c -> SM0 j Z -> SM0 j (c :: Z).
Proof.
  intros Hc [P [R [HP [HR E]]]]. exists (c :: P), R. subst. repeat split; auto.
  apply nz_cons; auto.
Qed.

Lemma SM0_app j P Z : nz P -> SM0 j Z -> SM0 j (P ++ Z).
Proof.
  intros HP [P1 [R [HP1 [HR E]]]]. exists (P ++ P1), R. subst. rewrite app_assoc.
  repeat split; auto. apply nz_app; auto.
Qed.

Lemma SM0_nz j P : nz P -> SM0 j P.
Proof. intros H. exists P, []. rewrite app_nil_r. repeat split; auto. constructor. Qed.

Lemma SM_cons2 j c Z : 2 <= c -> SM0 j Z -> SM j (c :: Z).
Proof.
  intros Hc [P [R [HP [HR E]]]]. subst. rewrite app_comm_cons. apply SM_intro; auto.
  - apply nz_cons; split; auto; lia.
  - intros _. split; [discriminate |]. intros E. injection E as E _. lia.
Qed.

Lemma pas_prefix c Z j Z' j' : 1%nat <= c -> pas Z j Z' j' -> pas (c :: Z) j (c :: Z') j'.
Proof.
  intros Hc Hp. destruct Hp.
  - rewrite app_comm_cons. apply pas_A. apply nz_cons; auto.
  - repeat rewrite app_comm_cons. apply pas_B; auto. apply nz_cons; auto.
  - repeat rewrite app_comm_cons. apply pas_C0. apply nz_cons; auto.
  - repeat rewrite app_comm_cons. apply pas_C1. apply nz_cons; auto.
Qed.

Lemma nz_last P n : nz (P ++ [n]) -> nz P /\ 1%nat <= n.
Proof. intros H. apply nz_app in H as [H1 H2]. apply nz_cons in H2. tauto. Qed.

(* Decomposition du prefixe par son dernier chiffre. *)
Lemma last_digit (P : list nat) : P <> [] -> exists P' n, P = P' ++ [n].
Proof.
  intros H. destruct (exists_last H) as [P' [n E]]. exists P', n. exact E.
Qed.

Lemma length_ge3 (P Z : list nat) (a b c : nat) : 3 <= length (P ++ a :: b :: c :: Z).
Proof. rewrite length_app. cbn. lia. Qed.

(* Conditions de tete du resultat au niveau superieur. *)
Definition TopOk (Z : list nat) (j : nat) : Prop := ~ (Z = [1%nat] /\ j = O) /\ Z <> [1%nat; O].

(* ---------- Fermeture combinatoire des sous-listes ----------
   Toute sous-liste du moule a un passage, dont le resultat est une sous-liste faible avec
   queue <> 1 ; les conditions de tete tiennent sauf pour la sous-liste [1] avec T0 (qui donne [1;0]). *)
Definition Concl (j : nat) (Z : list nat) : Prop :=
  j <> 1%nat -> exists Z' j', pas Z j Z' j' /\ j' <> 1%nat /\ SM0 j' Z' /\
    ((Z = [1%nat] /\ j = O) \/ TopOk Z' j').

Lemma sm_pas j Z : SM j Z -> Concl j Z.
Proof.
  revert Z. apply (SM_mut j (fun R => forall Z1, R = O :: 1%nat :: Z1 -> Concl j Z1) (Concl j)).
  - (* R_nil *) intros Z1 E. discriminate.
  - (* R_zero *) intros _ Z1 E. discriminate.
  - (* R_sub *) intros Z1 _ IH Z2 E. injection E as E. subst. exact IH.
  - (* SM_intro *) intros P R HP HR IHR Hcond Hj.
    destruct HR as [| Hj0 | Z1 HZ1].
    + (* R = [] : regle A *)
      rewrite app_nil_r. exists (P ++ [j]), O. repeat split.
      * apply pas_A, HP.
      * lia.
      * destruct j as [|j].
        { exists P, [O]. repeat split; auto. apply R_zero; reflexivity. }
        { apply SM0_nz. apply nz_app. split; [exact HP |]. apply nz_cons. split; [lia | constructor]. }
      * destruct (list_eq_dec Nat.eq_dec P [1%nat]) as [EP | EP].
        { destruct j as [|j].
          - left. subst. auto.
          - right. subst. split; [intros [E _]; discriminate | intros E; injection E; lia]. }
        { right. split.
          - intros [E _]. destruct P as [|x [|y P]]; cbn in E; try discriminate.
            injection E as E. lia.
          - intros E. destruct P as [|x [|y P]]; cbn in E.
            + discriminate.
            + injection E as E1 E2. subst. apply EP. reflexivity.
            + injection E as _ _ E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
    + (* R = [0], j = 0 : regle B finale ou C finale *)
      subst j. destruct (Hcond ltac:(discriminate)) as [Hne H1].
      destruct (last_digit P Hne) as [P' [n EP]]. subst P.
      apply nz_last in HP as [HP' Hn].
      destruct n as [|[|m]]; [lia | |].
      * (* n = 1 : C finale, P' = P'' ++ [a] *)
        assert (Hne' : P' <> []) by (intros E; subst; apply H1; reflexivity).
        destruct (last_digit P' Hne') as [P'' [a EP']]. subst P'.
        apply nz_last in HP' as [HP'' Ha]. destruct a as [|a]; [lia |].
        exists P'', (S a + 1 + 0). repeat split.
        { repeat rewrite <- app_assoc. apply (pas_C0 P'' a O HP''). }
        { lia. }
        { apply SM0_nz, HP''. }
        { right. split; [intros [_ E]; lia |].
          intros E. assert (nz [1%nat; O]) by (rewrite <- E; exact HP'').
          apply nz_cons in H as [_ H]. apply nz_cons in H as [H _]. lia. }
      * (* n = m + 2 : B finale *)
        exists (P' ++ [m; 1%nat; 1%nat]), O. repeat split.
        { repeat rewrite <- app_assoc.
          apply (pas_B P' m [] O [1%nat] O HP'). cbn. apply (pas_A [] 1%nat). constructor. }
        { lia. }
        { destruct m as [|m].
          - exists P', (O :: 1%nat :: [1%nat]). repeat split; auto. apply R_sub.
            apply (SM_intro O [1%nat] []); [repeat constructor | constructor | intros H; contradiction].
          - apply SM0_nz. apply nz_app. split; [exact HP' |]. unfold nz.
            repeat (apply Forall_cons; [lia |]). apply Forall_nil. }
        { right. split.
          - intros [E _]. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia.
          - intros E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
    + (* R = 0 1 Z1 : regle B recursive ou C *)
      destruct (Hcond ltac:(discriminate)) as [Hne H1].
      destruct (last_digit P Hne) as [P' [n EP]]. subst P.
      apply nz_last in HP as [HP' Hn].
      destruct n as [|[|m]]; [lia | |].
      * (* n = 1 : regle C, P' = P'' ++ [a] *)
        assert (Hne' : P' <> []) by (intros E; subst; apply H1; reflexivity).
        destruct (last_digit P' Hne') as [P'' [a EP']]. subst P'.
        apply nz_last in HP' as [HP'' Ha]. destruct a as [|a]; [lia |].
        exists (P'' ++ (S a + 1 + 1) :: Z1), j. repeat split.
        { repeat rewrite <- app_assoc. apply (pas_C1 P'' a O Z1 j HP''). }
        { exact Hj. }
        { apply SM0_app; auto. apply SM0_cons; [lia |]. apply SM_SM0, HZ1. }
        { right. split.
          - intros [E _]. destruct P'' as [|x [|y P'']]; cbn in E.
            + injection E as E1 E2. lia.
            + discriminate.
            + discriminate.
          - intros E. destruct P'' as [|x [|y P'']]; cbn in E.
            + injection E as E1 E2. lia.
            + injection E as E1 E2 E3. lia.
            + injection E as _ _ E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
      * (* n = m + 2 : B recursive sur 2 :: Z1 *)
        destruct (IHR Z1 eq_refl Hj) as [Z1' [j1 [Hp1 [Hj1 [HS1 _]]]]].
        exists (P' ++ m :: 1%nat :: 2 :: Z1'), j1. repeat split.
        { repeat rewrite <- app_assoc.
          apply (pas_B P' m (1%nat :: Z1) j (2 :: Z1') j1 HP'). cbn.
          apply pas_prefix; [lia | exact Hp1]. }
        { exact Hj1. }
        { destruct m as [|m].
          - exists P', (O :: 1%nat :: 2 :: Z1'). repeat split; auto. apply R_sub.
            apply SM_cons2; [lia | exact HS1].
          - apply SM0_app; auto. apply SM0_cons; [lia |]. apply SM0_cons; [lia |].
            apply SM0_cons; [lia | exact HS1]. }
        { right. split.
          - intros [E _]. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia.
          - intros E. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E. lia. }
Qed.

(* ---------- Du resultat brut au moule ---------- *)
Lemma sm0_moule j Z : SM0 j Z -> j <> 1%nat -> TopOk Z j -> Moule Z j \/ exists Y, Z = O :: Y.
Proof.
  intros [P [R [HP [HR E]]]] Hj [HT1 HT2]. subst Z.
  destruct P as [|x P].
  - (* prefixe vide *)
    destruct HR as [| Hj0 | Z1 HZ1].
    + left. split; [exact Hj |]. split; [intros [E _]; discriminate |]. left.
      apply (SM_intro _ [] []); [constructor | constructor | intros H; contradiction].
    + right. exists []. reflexivity.
    + right. exists (1%nat :: Z1). reflexivity.
  - left. split; [exact Hj |]. split; [exact HT1 |]. apply nz_cons in HP as [Hx HP].
    destruct HR as [| Hj0 | Z1 HZ1].
    + left. apply (SM_intro _ (x :: P) []).
      * apply nz_cons. split; assumption.
      * constructor.
      * intros H; contradiction.
    + (* reste [0] : la tete n'est pas "1 0" car Z <> [1;0] *)
      left. apply (SM_intro _ (x :: P) [O]).
      * apply nz_cons. split; assumption.
      * apply R_zero. assumption.
      * intros _. split; [discriminate |]. intros E. injection E as E1 E2. subst. apply HT2. reflexivity.
    + destruct (list_eq_dec Nat.eq_dec (x :: P) [1%nat]) as [E1 | E1].
      * right. exists Z1. split; [exact HZ1 | rewrite E1; reflexivity].
      * left. apply (SM_intro _ (x :: P) (O :: 1%nat :: Z1)).
        { apply nz_cons. split; assumption. }
        { apply R_sub. assumption. }
        { intros _. split; [discriminate | exact E1]. }
Qed.

(* ---------- Fermeture combinatoire du moule ----------
   Tout element du moule est de la forme E1 (1 0 1 Z), ou bien il a un passage dont le resultat
   est dans le moule ou commence par un bloc vide (debut de plongee). *)
Theorem fermeture_listes Ls j : Moule Ls j ->
  (exists Z, Ls = 1%nat :: O :: 1%nat :: Z) \/
  exists Ls' j', pas Ls j Ls' j' /\ (Moule Ls' j' \/ exists Y, Ls' = O :: Y).
Proof.
  intros [Hj [H1 [HS | [Z [HZ E]]]]].
  - right. destruct (sm_pas j Ls HS Hj) as [Ls' [j' [Hp [Hj' [HS0 Htop]]]]].
    exists Ls', j'. split; [exact Hp |].
    destruct Htop as [Hexc | HT].
    + exfalso. apply H1. exact Hexc.
    + apply sm0_moule; auto.
  - left. exists Z. exact E.
Qed.
