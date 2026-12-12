(* Machine 2 : fermeture en un passage de la famille PM resserree (carte F18 / F19), avec la liste exacte
   des cas restants.

   Famille resserree (decision du 9 decembre 2026, soir) : PS Ls (PM.v), sans tete "1 0 x 1 0 ..." ni
   "1 0 x 0 ..." (x >= 2). Les tetes "1 0 x 1 0" ne sont jamais atteintes (verification exhaustive sur les
   1 467 936 collisions de forme generale, hors Rocq) ; les tetes "1 0 x 0" ne sont atteintes que dans les
   onze configurations de Table11.v, qui sont des sorties a part (debut de plongee sur le mur W).

   Theoreme [fermeture_pm_g3] : depuis tout retour au mur  retour_g W c Ls j n R  (n >= 4, offset c) dont la
   liste est dans la famille resserree, ou bien la liste est l'un des deux cas restants [reste_pm3], ou bien la
   machine atteint sans s'arreter un retour au mur  retour_g W' c Ls' j' (n - k) R  (k <= 4) avec Ls' dans PM
   (PS Ls'), ou un debut de plongee sur un mur W'. Le mur W' est, selon le cas, W 111 (passages ordinaires,
   fin de niveau par bloc vide, [1; 0] et [1; 0; 1; 0] a toute queue), mur3 (W 111) (E1 puis E2),
   mur_k (b+1) (W 111) (F19 : 1 0 b Y, b >= 2) ou mur_k y (W 111 1110 1110) (1 0 1 0 y Y').

   Les deux cas restants : E1 suivie de "1 0" (liste 1 0 1 1 0 Z') et 1 0 1 0 y Y' avec un bloc vide dans Y'.
   Dans les deux, une marque generalisee 1^(3k + 1) (k >= 2) se retrouve devant "1 0" ou devant un bloc vide :
   l'obstacle decrit dans README.md pour F19. Ce theoreme n'est donc PAS une fermeture sans exception.
   De plus, l'appartenance du resultat Ls' a la famille resserree (absence des deux tetes exclues) n'est pas
   prouvee : seule PS Ls' l'est ; l'exclusion repose sur la verification hors Rocq. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 Plongee Niveau PM F19 F19Vide Table11 F1010.

(* ---------- La famille resserree ---------- *)
Definition tete10x10 (Z : list nat) : Prop := exists x X, Z = 1%nat :: O :: x :: 1%nat :: O :: X /\ 2 <= x.
Definition tete10x0 (Z : list nat) : Prop := exists x X, Z = 1%nat :: O :: x :: O :: X /\ 2 <= x.
Definition PM2 (Ls : list nat) (j : nat) : Prop := PS Ls /\ ~ tete10x10 Ls /\ ~ tete10x0 Ls.

(* Les deux cas restants. *)
Definition reste_pm3 (Ls : list nat) (j : nat) : Prop :=
  (exists Z', Ls = 1%nat :: O :: 1%nat :: 1%nat :: O :: Z')
  \/ (exists y Y', Ls = 1%nat :: O :: 1%nat :: O :: y :: Y' /\ ~ nz Y').

(* ---------- Petits lemmes sur PS ---------- *)

(* Ce qui suit "1 0" dans une liste de PM est dans PM. *)
Lemma PS_10_tail X : PS (1%nat :: O :: X) -> PS X.
Proof.
  intros H. inversion H as [P R HP HR Hc E | P a HP Ha E].
  - destruct P as [|p [|q P0]].
    + cbn in E. subst R. inversion HR; subst; discriminate.
    + cbn in E. injection E as _ E2. subst R. inversion HR; subst; assumption.
    + cbn in E. injection E as _ E2 _. subst q. apply nz_cons in HP as [_ HP]. apply nz_cons in HP as [Hq _]. lia.
  - destruct P as [|p [|q P0]].
    + cbn in E. injection E as E1 _. lia.
    + cbn in E. injection E as _ E2 _. lia.
    + cbn in E. injection E as _ E2 _. subst q. apply nz_cons in HP as [_ HP]. apply nz_cons in HP as [Hq _]. lia.
Qed.

(* La queue d'une liste de PM est dans PM des qu'elle ne commence pas par un bloc vide. *)
Lemma PS_tail b Y : PS (b :: Y) -> headok Y -> PS Y.
Proof.
  intros H HY. inversion H as [P R HP HR Hc E | P a HP Ha E].
  - destruct P as [|p P0].
    + cbn in E. subst R. exfalso. apply (Hc ltac:(discriminate)). reflexivity.
    + cbn in E. injection E as _ E2. subst Y. apply nz_cons in HP as [_ HP0].
      apply PS_intro; [exact HP0 | exact HR |].
      intros HR0 E0. subst P0. destruct HR as [| Z HZ]; [apply HR0; reflexivity |]. cbn in HY. lia.
  - destruct P as [|p P0].
    + cbn in E. injection E as _ E2. subst Y. cbn in HY. lia.
    + cbn in E. injection E as _ E2. subst Y. apply nz_cons in HP as [_ HP0]. apply PS_zz; assumption.
Qed.

(* ---------- Sortie d'un resultat brut PS0 : retour dans PM, ou fin de niveau par bloc vide ---------- *)
Lemma sortie_ps0 W' c (Hc : offset c) Ls' j' m R : PS0 Ls' ->
  exists K, retour_g W' c Ls' j' m R -->* K /\
    ((exists Ls'' j'', K = retour_g W' c Ls'' j'' m R /\ PM Ls'' j'') \/ plongee_depuis W' K).
Proof.
  intros [H | [Z1 [HZ1 E]]].
  - exists (retour_g W' c Ls' j' m R). split; [apply evstep_refl |]. left. exists Ls', j'. auto.
  - subst Ls'. destruct (fin_niveau_bloc_vide_g W' c Hc Z1 j' m R (PS_headok Z1 HZ1)) as [R' [_ Hr]].
    exists (W' <{{A}} [1;0;0;1;1;1;1] *> [1] *> R'). split; [apply progress_evstep, Hr |].
    right. exists ([0;0;1;1;1;1;1] *> R'). reflexivity.
Qed.

(* Composition : un passage vers retour_g W' ... Ls' avec PS0 Ls', puis la sortie. *)
Lemma passage_puis_sortie W c (Hc : offset c) Ls j n R W' Ls' j' k : k <= 4 -> PS0 Ls' ->
  retour_g W c Ls j n R -->+ retour_g W' c Ls' j' (n - k) R ->
  exists W'' K, retour_g W c Ls j n R -->+ K /\
    ( (exists Ls'' j'' k', k' <= 4 /\ K = retour_g W'' c Ls'' j'' (n - k') R /\ PM Ls'' j'')
    \/ plongee_depuis W'' K ).
Proof.
  intros Hk HL' H. destruct (sortie_ps0 W' c Hc Ls' j' (n - k) R HL') as [K [HK Hres]].
  exists W', K. split; [eapply progress_evstep_trans; [exact H | exact HK] |].
  destruct Hres as [[Ls'' [j'' [E HM]]] | Hpl]; [left; exists Ls'', j'', k; auto | right; exact Hpl].
Qed.

(* ---------- Le theoreme ---------- *)
Theorem fermeture_pm_g3 W c (Hc : offset c) Ls j n R : PM2 Ls j -> 4 <= n ->
  reste_pm3 Ls j \/
  exists W' K, retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j' k, k <= 4 /\ K = retour_g W' c Ls' j' (n - k) R /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros [HL [H1 H2]] Hn.
  destruct (fermeture_pm_g W c Hc Ls j n R HL Hn) as [[X EX] | [k [K [Hk [HK Hres]]]]].
  2:{ right. exists (W <* [1;1;1]), K. split; [exact HK |].
      destruct Hres as [[Ls' [j' [E HM]]] | Hpl]; [left; exists Ls', j', k; auto | right; exact Hpl]. }
  subst Ls. pose proof (PS_10_tail X HL) as HX.
  destruct (tete10_cas X HL) as [[Z [EZ HZ]] | [[Z1 [EZ HZ1]] | [EX0 | [b [Y [EY Hb]]]]]].
  - (* E1 : 1 0 1 Z, headok Z *)
    subst X. pose proof (PS_tail 1%nat Z HX HZ) as HZps.
    destruct (tete10_dec Z) as [[Z' EZ'] | Ht].
    + left. left. exists Z'. subst Z. reflexivity.
    + right. destruct (ps_pas Z HZps Ht j) as [Z1 [j1 [Hp HZ1]]].
      destruct (E1_E2_g W c Hc Z j Z1 j1 n R Hp Hn) as [k [Hk H]].
      exact (passage_puis_sortie W c Hc _ j n R _ Z1 j1 k Hk HZ1 H).
  - (* E1 suivie d'un bloc vide : 1 0 1 0 Z1 *)
    subst X. destruct Z1 as [|y Y'].
    + right. destruct (fin_niveau_1010_j_plongee W c Hc j n R Hn) as [K [HK Hpl]].
      exists (W <* [1;1;1]), K. auto.
    + destruct (Forall_dec (fun x => 1%nat <= x) (fun x => le_dec 1%nat x) Y') as [HY | HY].
      * right. destruct (passage_1010 W c Hc y Y' j n R HY Hn) as [k [Hk H]].
        exact (passage_puis_sortie W c Hc _ j n R _ (Y' ++ [j]) O k Hk (PS_A Y' j HY) H).
      * left. right. exists y, Y'. auto.
  - (* [1; 0] *)
    subst X. right. destruct (fin_niveau_10_j_plongee W c Hc j n R Hn) as [K [HK Hpl]].
    exists (W <* [1;1;1]), K. auto.
  - (* F19 : 1 0 b Y, b >= 2 *)
    subst X. destruct (tete10_dec Y) as [[Y' EY'] | Ht].
    + exfalso. apply H1. exists b, Y'. subst Y. auto.
    + assert (HY : headok Y).
      { destruct Y as [|y Y']; cbn; [exact I |]. destruct y as [|y]; [| lia].
        exfalso. apply H2. exists b, Y'. auto. }
      pose proof (PS_tail b Y HX HY) as HYps. right.
      destruct (F19_pm W c Hc b Y j n R HYps Ht Hn) as [k [L1 [j1 [Hk [H HL1]]]]].
      exact (passage_puis_sortie W c Hc _ j n R _ L1 j1 k Hk HL1 H).
Qed.

(* Les onze sorties a part (tetes "1 0 x 0", x >= 2) : debut de plongee sur le mur W (Table11.v). *)
Corollary sorties_table11 W c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists K, retour_g W c Ls O n R -->+ K /\ plongee_depuis W K.
Proof. apply table11_plongee. Qed.
