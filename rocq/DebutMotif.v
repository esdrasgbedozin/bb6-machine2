(* Machine 2 : d'ou vient le motif  1^6 0 0 1^6 0 1^7  (16 decembre 2026, Claude Opus 5.5).

   Les 3 vrais contextes qui ont demande CtxNaissance.RN_phi_motif (bb6/invariant/seance22/retours_motif.py) sont au
   passage 2, pas 2 687, 241 534 et 241 693. Ils ne tombent dans aucun calcul fixe deja prouve (Phi, Phi avec obstacle) :
   le motif nait des le debut de la trajectoire (pas 1 470, apres le premier domino du pas 386), c'est un reste du
   depart, pas de Phi. Ce fichier le prouve par calcul fixe, comme Assemblage.premier_retour : depuis le ruban vide, la
   machine atteint au pas 2 687 le retour  [2] T2, decalage 6, mur 1^12, sept zeros, puis le motif et le ruban vide. *)

From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles DefsK Phi Assemblage.

Theorem retour_motif : c0 -->+ retour_k (const 0 <* [1]^^12) 1 6 [2] 2 7
  ([1]^^6 *> [0;0] *> [1]^^6 *> [0] *> [1]^^7 *> const 0).
Proof. unfold retour_k, qz. calcul_fixe 2686. Qed.
