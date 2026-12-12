(* Machine 2 : theoreme de fermeture pour les passages ordinaires et E1.
   Depuis toute configuration au retour au mur dont la liste est dans le moule, la machine atteint
   (en au moins un pas, sans s'arreter) : un retour dans le moule, ou un retour dont la liste commence
   par un bloc vide (debut de plongee), ou le resultat de E1 (marque 3 = 1^10, liste Z).
   Valable pour les trois decalages de queue (c = 6, 7, 2).
   La phase E2 (34 passages avec la marque 3) est traitee dans E2.v. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule.

Lemma SM_headok j Z : SM j Z -> headok Z.
Proof.
  intros H. inversion H as [P R HP HR Hc E]; subst.
  destruct P as [|x P].
  - destruct HR; cbn.
    + exact I.
    + destruct (Hc ltac:(discriminate)) as [Hn _]. exfalso; apply Hn; reflexivity.
    + destruct (Hc ltac:(discriminate)) as [Hn _]. exfalso; apply Hn; reflexivity.
  - cbn. apply nz_cons in HP. tauto.
Qed.

(* Fermeture avec contexte droit explicite : n >= 4 zeros apres la queue, k <= 4 consommes
   (aucun dans le cas E1, qui ne lit pas la queue). *)
Theorem fermeture_g W c (Hc : offset c) Ls j n R : Moule Ls j -> 4 <= n ->
  exists k K, k <= 4 /\ retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j', K = retour_g (W <* [1;1;1]) c Ls' j' (n - k) R /\ Moule Ls' j')
    \/ (exists Y j', K = retour_g (W <* [1;1;1]) c (O :: Y) j' (n - k) R)
    \/ (exists Z, Ls = 1%nat :: O :: 1%nat :: Z /\ k = O /\
          K = W <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks Z *> qz c j n R) ).
Proof.
  intros HM Hn. destruct (fermeture_listes Ls j HM) as [[Z E] | [Ls' [j' [Hp Hres]]]].
  - (* E1 *)
    subst Ls. destruct HM as [_ [_ [HS | [Z' [HZ' E']]]]].
    + (* la forme 1 0 1 Z n'est pas une sous-liste : contradiction avec les conditions de tete *)
      exfalso. inversion HS as [P R0 HP HR Hcd E]; subst.
      destruct P as [|x [|y P]].
      * cbn in E. subst R0. inversion HR.
      * cbn in E. injection E as E1 E2. subst. destruct (Hcd ltac:(discriminate)) as [_ H1].
        apply H1; reflexivity.
      * cbn in E. injection E as E1 E2 E3. subst. apply nz_cons in HP as [_ HP].
        apply nz_cons in HP as [Hy _]. lia.
    + injection E' as E'. subst Z'.
      exists O, (W <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks Z *> qz c j n R). split; [lia |]. split.
      * apply E1_g; [exact Hc |]. apply (SM_headok j Z HZ').
      * right. right. exists Z. auto.
  - (* passage ordinaire *)
    destruct (passage_g W c Hc Ls j Ls' j' n R Hp Hn) as [k [Hk Hpass]].
    exists k, (retour_g (W <* [1;1;1]) c Ls' j' (n - k) R). split; [exact Hk |]. split; [exact Hpass |].
    destruct Hres as [HM' | [Y E]].
    + left. exists Ls', j'. split; [reflexivity | exact HM'].
    + right. left. subst Ls'. exists Y, j'. reflexivity.
Qed.

(* Le cas const 0 (enonce d'origine). *)
Theorem fermeture W c (Hc : offset c) Ls j : Moule Ls j ->
  exists k, retour W c Ls j -->+ k /\
    ( (exists Ls' j', k = retour (W <* [1;1;1]) c Ls' j' /\ Moule Ls' j')
    \/ (exists Y j', k = retour (W <* [1;1;1]) c (O :: Y) j')
    \/ (exists Z, Ls = 1%nat :: O :: 1%nat :: Z /\
          k = W <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks Z *> queue c j) ).
Proof.
  intros HM. destruct (fermeture_g W c Hc Ls j 4 (const 0) HM (le_n 4)) as [k [K [_ [HK Hres]]]].
  rewrite retour_g_const_any in HK. exists K. split; [exact HK |].
  destruct Hres as [[Ls' [j' [E HM']]] | [[Y [j' E]] | [Z [E1 [_ E2]]]]].
  - left. exists Ls', j'. rewrite retour_g_const_any in E. auto.
  - right. left. exists Y, j'. rewrite retour_g_const_any in E. exact E.
  - right. right. exists Z. rewrite qz_const_any in E2. auto.
Qed.

(* Le cas r = 0 tel qu'il etait enonce avant la generalisation. *)
Corollary fermeture_r0 W Ls j : Moule Ls j ->
  exists k, retour W 6 Ls j -->+ k /\
    ( (exists Ls' j', k = retour (W <* [1;1;1]) 6 Ls' j' /\ Moule Ls' j')
    \/ (exists Y j', k = retour (W <* [1;1;1]) 6 (O :: Y) j')
    \/ (exists Z, Ls = 1%nat :: O :: 1%nat :: Z /\
          k = W <* [1;1;1] {{A}}> [0] *> [1]^^10 *> blocks Z *> queue 6 j) ).
Proof. apply fermeture. left. reflexivity. Qed.
