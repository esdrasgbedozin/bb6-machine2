(* Machine 2 : le depart [2; 3; 1; 0] T0 c = 2 de Phi avec obstacle (PhiObstacle.phi_obstacle_8), 17 decembre 2026,
   Claude Opus 5.5 (sans Fable, demande d'Esdras).

   Son niveau est un calcul fixe sur les listes : 11 passages (regles du fond C0, A, A, A, A, C0, A, A, A, A, C0),
   donc p = 11 et a = 8 passages de regle A, jusqu'a [0; 1; 2] T3 (mort par bloc vide en tete). Les termes des
   passages sont generes par bb6/invariant/seance26/gen_2310.py (miroir de Defs.pas). Ne avec n0 >= 40 zeros, le
   niveau meurt avec n0 - 32 >= 8 zeros, lu par sa lecture longue (LoiZeros3.longue_4) : la conclusion de LoiZeros3
   pour cette mort. Mesure (seance23) : n0 >= 40 sur les 20 cas reels, marge nulle au pire. *)

From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia Streams.
Import ListNotations.
From Machine2 Require Import Defs Regles DefsK LoiZeros LoiZerosBudget LoiZeros3.

Lemma pas_2310_0 : pasC [2%nat; 3%nat; 1%nat; 0%nat] 0%nat [2%nat] 4%nat.
Proof. exact (pasC_C0 [2%nat] 2%nat 0%nat ltac:(repeat constructor)). Qed.

Lemma pas_2310_1 : pasA [2%nat] 4%nat [2%nat; 4%nat] 0%nat.
Proof. exact (pasA_A [2%nat] 4%nat ltac:(repeat constructor)). Qed.

Lemma pas_2310_2 : pasA [2%nat; 4%nat] 0%nat [2%nat; 4%nat; 0%nat] 0%nat.
Proof. exact (pasA_A [2%nat; 4%nat] 0%nat ltac:(repeat constructor)). Qed.

Lemma pas_2310_3 : pasA [2%nat; 4%nat; 0%nat] 0%nat [2%nat; 2%nat; 1%nat; 1%nat] 0%nat.
Proof. exact (pasA_B [2%nat] 2%nat [] 0%nat _ _ ltac:(repeat constructor) (pasA_A [] 1%nat ltac:(repeat constructor))). Qed.

Lemma pas_2310_4 : pasA [2%nat; 2%nat; 1%nat; 1%nat] 0%nat [2%nat; 2%nat; 1%nat; 1%nat; 0%nat] 0%nat.
Proof. exact (pasA_A [2%nat; 2%nat; 1%nat; 1%nat] 0%nat ltac:(repeat constructor)). Qed.

Lemma pas_2310_5 : pasC [2%nat; 2%nat; 1%nat; 1%nat; 0%nat] 0%nat [2%nat; 2%nat] 2%nat.
Proof. exact (pasC_C0 [2%nat; 2%nat] 0%nat 0%nat ltac:(repeat constructor)). Qed.

Lemma pas_2310_6 : pasA [2%nat; 2%nat] 2%nat [2%nat; 2%nat; 2%nat] 0%nat.
Proof. exact (pasA_A [2%nat; 2%nat] 2%nat ltac:(repeat constructor)). Qed.

Lemma pas_2310_7 : pasA [2%nat; 2%nat; 2%nat] 0%nat [2%nat; 2%nat; 2%nat; 0%nat] 0%nat.
Proof. exact (pasA_A [2%nat; 2%nat; 2%nat] 0%nat ltac:(repeat constructor)). Qed.

Lemma pas_2310_8 : pasA [2%nat; 2%nat; 2%nat; 0%nat] 0%nat [2%nat; 2%nat; 0%nat; 1%nat; 1%nat] 0%nat.
Proof. exact (pasA_B [2%nat; 2%nat] 0%nat [] 0%nat _ _ ltac:(repeat constructor) (pasA_A [] 1%nat ltac:(repeat constructor))). Qed.

Lemma pas_2310_9 : pasA [2%nat; 2%nat; 0%nat; 1%nat; 1%nat] 0%nat [2%nat; 0%nat; 1%nat; 2%nat; 1%nat; 0%nat] 0%nat.
Proof. exact (pasA_B [2%nat] 0%nat [1%nat; 1%nat] 0%nat _ _ ltac:(repeat constructor) (pasA_A [2%nat; 1%nat] 0%nat ltac:(repeat constructor))). Qed.

Lemma pas_2310_10 : pasC [2%nat; 0%nat; 1%nat; 2%nat; 1%nat; 0%nat] 0%nat [0%nat; 1%nat; 2%nat] 3%nat.
Proof. exact (pasC_B [] 0%nat [1%nat; 2%nat; 1%nat; 0%nat] 0%nat _ _ ltac:(repeat constructor) (pasC_C0 [2%nat] 1%nat 0%nat ltac:(repeat constructor))). Qed.

Lemma chaineAC_2310 : chaineAC 11 8 [2%nat; 3%nat; 1%nat; 0%nat] 0 [0%nat; 1%nat; 2%nat] 3%nat.
Proof. exact (cAC_C _ _ _ _ _ _ _ _ pas_2310_0 (cAC_A _ _ _ _ _ _ _ _ pas_2310_1 (cAC_A _ _ _ _ _ _ _ _ pas_2310_2 (cAC_A _ _ _ _ _ _ _ _ pas_2310_3 (cAC_A _ _ _ _ _ _ _ _ pas_2310_4 (cAC_C _ _ _ _ _ _ _ _ pas_2310_5 (cAC_A _ _ _ _ _ _ _ _ pas_2310_6 (cAC_A _ _ _ _ _ _ _ _ pas_2310_7 (cAC_A _ _ _ _ _ _ _ _ pas_2310_8 (cAC_A _ _ _ _ _ _ _ _ pas_2310_9 (cAC_C _ _ _ _ _ _ _ _ pas_2310_10 (cAC_0 _ _)))))))))))). Qed.

(* p = 11, a = 8, fin [0, 1, 2] T3 *)

Theorem figee_2310_loi W n0 R : 40 <= n0 ->
  retour_g W 2 [2; 3; 1%nat; O] O n0 R -->* retour_g (W <* [1]^^33) 2 [O; 1%nat; 2] 3 (n0 - 32) R /\
  LectureLongue (W <* [1]^^33) 2 [O; 1%nat; 2] 3 (n0 - 32) R /\
  exists R', [0]^^(n0 - 32) *> R = [0]^^8 *> R'.
Proof.
  intros Hn. assert (H := loi_zeros_niveau W 2 (or_intror (or_intror eq_refl)) 11 8 _ _ _ _ n0 R chaineAC_2310 ltac:(lia)).
  replace (n0 - 4 * 8) with (n0 - 32) in H by lia. replace (3 * 11) with 33 in H by lia.
  destruct H as [H1 H2]. split; [exact H1 |]. split; [| exact H2].
  apply longue_4; [right; right; reflexivity | exact I | lia].
Qed.
