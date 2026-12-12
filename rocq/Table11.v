(* Machine 2 : les onze configurations "1 0 x 0 ..." (x >= 2) effectivement atteintes (carte F19).

   Decision (9 decembre 2026, soir) : la famille PM est resserree ; les listes qui commencent par
   "1 0 x 1 0" (x >= 2) ne sont jamais atteintes, et les listes qui commencent par "1 0 x 0" (x >= 2)
   ne sont atteintes que dans onze configurations finies (toutes issues de petits compteurs c = 2),
   toutes avec la queue T0 :
     [1;0;2;0] 1^6, [1;0;2;0;0] 1^6, [1;0;2;0;0;2;0;1] 1^6, [1;0;2;0;0;2;0;2] 1^7, [1;0;2;0;0;2;0;4] 1^2,
     [1;0;2;0;2;0;1] 1^6, [1;0;2;0;2;0;2] 1^7, [1;0;2;0;2;0;4] 1^2, [1;0;4;0;1] 1^6, [1;0;4;0;2] 1^7,
     [1;0;4;0;4] 1^2.
   Pour chacune, par calcul direct ([execute]), depuis le retour au mur  retour_g W c Ls 0 n R  avec un
   mur W quelconque a gauche et un contexte R quelconque a droite (n >= 4 zeros) : la machine atteint en
   207 a 337 pas le debut de plongee sur le mur W (tete en A sur le sommet de W, un 1 a sa droite),
   en lisant exactement quatre zeros au-dela de la queue et sans jamais lire le mur avant. Le lemme
   [Plongee.plongee] prend ensuite le relais. Le ruban droit au debut de plongee est explicite dans chaque
   enonce (il commence par 1 0^6 1^6 : la marque et le bloc "1" ont fondu en 1^6 isole). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Niveau.

Ltac table_exec c := intros Hn; unfold retour_g; rewrite (qz_4 c 0 _ _ Hn);
  replace (c + 3 * 0) with c by lia; cbn [blocks blk lpow]; cbn; execute.

(* ---------- Les onze lemmes ---------- *)
Theorem t1020_6 W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 2; O] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 6. Qed.

Theorem t10200_6 W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 2; O; O] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 6. Qed.

Theorem t10200201_6 W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 2; O; O; 2; O; 1%nat] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 6. Qed.

Theorem t10200202_7 W n R : 4 <= n ->
  retour_g W 7 [1%nat; O; 2; O; O; 2; O; 2] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 7. Qed.

Theorem t10200204_2 W n R : 4 <= n ->
  retour_g W 2 [1%nat; O; 2; O; O; 2; O; 4] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 2. Qed.

Theorem t1020201_6 W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 2; O; 2; O; 1%nat] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 6. Qed.

Theorem t1020202_7 W n R : 4 <= n ->
  retour_g W 7 [1%nat; O; 2; O; 2; O; 2] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 7. Qed.

Theorem t1020204_2 W n R : 4 <= n ->
  retour_g W 2 [1%nat; O; 2; O; 2; O; 4] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 2. Qed.

Theorem t10401_6 W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 4; O; 1%nat] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;0;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 6. Qed.

Theorem t10402_7 W n R : 4 <= n ->
  retour_g W 7 [1%nat; O; 4; O; 2] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;0;1;1;1;1;1;1;0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 7. Qed.

Theorem t10404_2 W n R : 4 <= n ->
  retour_g W 2 [1%nat; O; 4; O; 4] O n R -->+
  W <{{A}} [1;0;0;0;0;0;0;1;1;1;1;1;1;1;1;1;1;1;1;0;1;1;1;0;1;1;1;1;1;1;1;1;1;1;1;1;0;0;1;1;1;1;1;1] *> [0]^^(n - 4) *> R.
Proof. table_exec 2. Qed.

(* ---------- La table, et l'enonce groupe ---------- *)
(* Les onze configurations (decalage c, liste), toutes avec la queue T0. *)
Definition table11 : list (nat * list nat) :=
  [ (6, [1%nat; O; 2; O]); (6, [1%nat; O; 2; O; O]); (6, [1%nat; O; 2; O; O; 2; O; 1%nat]);
    (7, [1%nat; O; 2; O; O; 2; O; 2]); (2, [1%nat; O; 2; O; O; 2; O; 4]); (6, [1%nat; O; 2; O; 2; O; 1%nat]);
    (7, [1%nat; O; 2; O; 2; O; 2]); (2, [1%nat; O; 2; O; 2; O; 4]); (6, [1%nat; O; 4; O; 1%nat]);
    (7, [1%nat; O; 4; O; 2]); (2, [1%nat; O; 4; O; 4]) ].

(* Depuis chacune des onze configurations (mur W et contexte R quelconques, n >= 4 zeros), la machine
   atteint sans s'arreter un debut de plongee sur le mur W. *)
Theorem table11_plongee W c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists K, retour_g W c Ls O n R -->+ K /\ plongee_depuis W K.
Proof.
  intros Hin Hn. unfold table11 in Hin. cbn in Hin.
  repeat match goal with
  | H : (_, _) = (_, _) \/ _ |- _ => destruct H as [E | H]; [injection E as Ec El; subst c Ls |]
  | H : False |- _ => contradiction
  end.
  - eexists. split; [apply (t1020_6 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t10200_6 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t10200201_6 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t10200202_7 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t10200204_2 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t1020201_6 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t1020202_7 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t1020204_2 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t10401_6 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t10402_7 W n R Hn) | eexists; reflexivity].
  - eexists. split; [apply (t10404_2 W n R Hn) | eexists; reflexivity].
Qed.

(* Enchainement avec la plongee : le mur W = W0 1^m 1 est mange en entier (3 (m + 1) pas). *)
Corollary table11_plongee_complete W0 m c Ls n R : In (c, Ls) table11 -> 4 <= n ->
  exists r, retour_g (W0 <* [1]^^m <* [1]) c Ls O n R -->+ W0 <{{A}} [1] *> [0]^^(S m) *> r.
Proof.
  intros Hin Hn. destruct (table11_plongee (W0 <* [1]^^m <* [1]) c Ls n R Hin Hn) as [K [HK [r E]]].
  subst K. exists r. eapply progress_evstep_trans; [exact HK | apply (plongee_evstep m W0 r)].
Qed.
