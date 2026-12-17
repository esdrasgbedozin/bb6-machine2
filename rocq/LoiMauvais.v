(* Machine 2 : le compteur [1] T1 a decalage 7 (ou 2) n'est pas atteignable (16 decembre 2026, Claude Opus 5.5).

   Le banc d'arret de la seance 13 gardait 2 arrets a 44 cases, tous deux avec le compteur  [1] c = 7 j = 1 , que le
   depliage borne de [Atteint] n'atteint pas (bb6/invariant/seance22/parite-RESULTATS.md). Ce fichier le prouve.

   [Mv k L] : la forme MAUVAIS, l'ensemble arriere de la cible  [1] a marque 1  par les regles de niveau sans passage :
   L = blocs ++ [1], chaque bloc  0 0  (pont_k_00, marque k >= 2, rend la marque 1),  0 (y+1)  (pont_k_bloc, marque
   k >= 2, rend y + 2) ou  1 0 x  (fusion_10_k_g, toute marque, rend x + 2).
   Lemme cle [pas_pas_mv] : une sortie de passage a queue T1 n'a jamais cette forme (regles A et C0 : queue <> 1 ;
   C1 : la sortie commence par un chiffre >= 3 apres un prefixe sans zero ; B : recurrence sur la sortie interne).
   Theoreme [atteint_pas_mv] : par induction sur [Atteint], pour un decalage c <> 6, aucun compteur atteint a queue T1
   n'a la forme MAUVAIS (les departs, vestiges et F10 ont une queue <> 1 ; jonction et reliquats ont c = 6 ; les
   regles de niveau remontent la forme vers leur premisse). *)

From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles CtxNaissance.

Inductive Mv : nat -> list nat -> Prop :=
| Mv_cible : Mv 1 [1%nat]
| Mv_00 k Y : 2 <= k -> Mv 1 Y -> Mv k (O :: O :: Y)
| Mv_bloc k y Y : 2 <= k -> Mv (y + 2) Y -> Mv k (O :: S y :: Y)
| Mv_fus k x X : Mv (x + 2) X -> Mv k (1%nat :: O :: x :: X).

Lemma nz_tete p P : nz (p :: P) -> 1 <= p /\ nz P.
Proof. intros H. inversion H; subst. auto. Qed.

Lemma sortie_C1 k P z Y : nz P -> 3 <= z -> ~ Mv k (P ++ z :: Y).
Proof.
  intros HP Hz Hm. remember (P ++ z :: Y) as L eqn:E.
  destruct Hm as [| k0 Y0 Hk HY | k0 y Y0 Hk HY | k0 x X0 HX].
  - destruct P as [| p P]; cbn in E; injection E as E1 E2; [lia | destruct P; discriminate].
  - destruct P as [| p P]; cbn in E; injection E as E1 E2; [lia | subst; apply nz_tete in HP; lia].
  - destruct P as [| p P]; cbn in E; injection E as E1 E2; [lia | subst; apply nz_tete in HP; lia].
  - destruct P as [| p P]; cbn in E; injection E as E1 E2; [lia |].
    destruct P as [| p2 P]; cbn in E2; injection E2 as E3 E4; [lia |].
    subst. apply nz_tete in HP as [_ HP]. apply nz_tete in HP. lia.
Qed.

Lemma pas_pas_mv L j L' j' : pas L j L' j' -> j' = 1%nat -> forall k, ~ Mv k L'.
Proof.
  intros H. induction H as [Ls j HLs | P m X j X' j' HP Hint IH | P a j HP | P a b Y j HP];
    intros Hj k Hm.
  - discriminate.
  - specialize (IH Hj). remember (P ++ m :: 1%nat :: X') as L eqn:E.
    destruct Hm as [| k0 Y0 Hk HY | k0 y Y0 Hk HY | k0 x X0 HX];
      destruct P as [| p [| p2 P]]; cbn in E; inversion E; subst;
      try (apply nz_tete in HP; lia);
      try (apply nz_tete in HP as [_ HP]; apply nz_tete in HP; lia);
      try discriminate; try (destruct P; discriminate).
    all: first [exact (IH _ HY) | exact (IH _ HX)].
  - lia.
  - refine (sortie_C1 _ _ _ _ HP _ Hm). lia.
Qed.

Theorem atteint_pas_mv k c L j : Atteint k c L j -> c <> 6%nat -> j = 1%nat -> ~ Mv k L.
Proof.
  intros H. induction H; intros Hc Hj Hm;
    try discriminate; try (subst; lia); try (apply Hc; reflexivity).
  (* At_pas, At_reveil : la conclusion est une sortie de passage *)
  all: try (match goal with Hp : pas _ _ ?L' ?j' |- _ => exact (pas_pas_mv _ _ _ _ Hp Hj _ Hm) end).
  (* E1, fusion 10, ponts : on remet devant la liste le bloc lu, la premisse a la forme MAUVAIS *)
  all: match goal with IH : _ -> _ -> ~ Mv _ _ |- _ => apply IH; [exact Hc | exact Hj |] end.
  all: first [ exact (Mv_fus _ _ _ Hm) | exact (Mv_fus _ 1 _ Hm)
             | apply Mv_00; [lia | exact Hm]
             | apply Mv_bloc; [lia | exact Hm] ].
Qed.

Corollary pas_atteint_1_7 : ~ Atteint 1 7 [1%nat] 1.
Proof. intros H. exact (atteint_pas_mv _ _ _ _ H ltac:(discriminate) eq_refl Mv_cible). Qed.

Corollary pas_atteint_1_2 : ~ Atteint 1 2 [1%nat] 1.
Proof. intros H. exact (atteint_pas_mv _ _ _ _ H ltac:(discriminate) eq_refl Mv_cible). Qed.
