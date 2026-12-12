(* Machine 2 : reveil d'une liste gelee (carte F22, anciennement F9, F11 et F15), 10 decembre 2026.

   Mecanisme (banc bb6/collision/f9/ et bb6/collision/audit/, valide par Esdras le 10 decembre) : un compteur R
   (decalage c, liste L, queue Tj) heurte a g <= 3 zeros une liste gelee  1^7 blocks(F') 0 1^cF  (fin de niveau a
   bloc vide en tete, F = 0 :: 1 :: F'). En UN passage de la machine (276 a 626 pas ici), le compteur R est balaye
   sous un mur neuf de deux uns et la liste gelee redevient un compteur a marque 1 :

       retour_g W c L j g (1^7 blocks F' 0 1^cF 0^z 0^n r)  -->+  retour_g (W <* xs) cF F1 0 (e + n) r

   avec  pas F' 0 F1 0  (regle C1 pour F' = 2^k ++ [1;0;1;1] : F1 = 2^(k-1) ++ [4;1], z = 0 ; regle A pour
   F' = 2^k ++ [1;2;1;1] : F1 = F' ++ [0], z = 4), et  W <* xs = W 111 | 0 0 | rstack L' | D(c, j, g) | 1 1
   (lu de W vers la tete ; L' = L si L est sans bloc vide ; voir ARRET_F9.md, section 2b, pour D).

   Ce fichier prouve ce passage par calcul reflexif (TM.multistep_c evalue par vm_compute, comme Phi.v) pour douze
   cas concrets (L, j, g, k, s, cF fixes), le mur W et le contexte droit 0^n r restant symboliques : la tete ne
   lit jamais W (verifie par le generateur bb6/collision/audit/generer_reveil.py, qui a ecrit ces enonces) et ne lit
   que z zeros au-dela de la queue gelee. Puis la famille prouvee (FermetureK.fermeture_pm_complete) prend le relais
   sur le mur neuf (corollaires *_famille) : c'est la fleche F22 -> F18 de la carte, pour ces cas.

   Ce qui n'est PAS prouve ici : le passage pour L, j, k quelconques (il faut un lemme de balayage de L comme
   Regles.finale et un passage `pas` abstrait sur F' : enonce general en fin de fichier, non demontre) ; les cas
   irreguliers (c = 7 avec g pair, c = 2 avec g = 1 : absorption d'abord, reveil un ou plusieurs passages plus tard).

   Fond sur les debris D : le fragment `1111 0` de D(6, 0, 2), D(6, 0, 3) et de rstack L' quand L' contient `0, 1`
   est exactement  mur_pont 0  de la grammaire MurK (DefsK.mur_pont : W 1 (110)^m 1110, m = 0) : sa traversee par le
   front de plongee est PlongeeK.traversee_pont (debris 0 0 111, relus comme les chiffres 0, 1). Le `0 0` interieur
   de D(7, j, g impair) est un fond ordinaire (Fond.fond_debris). Les deux « formes de fond nouvelles » de
   ARRET_F9.md, section 3, point 2, sont donc couvertes par les definitions existantes : voir traversee_1111_0 et
   fond_D602 ci-dessous. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Fond PM Niveau DefsK FermetureK PlongeeK.

(* Un calcul fixe de k + 1 pas, par evaluation reflexive (TM.multistep_c, vm_compute), comme Phi.v. *)
Ltac calcul_fixe k := apply multistep_progress with (n := k); apply multistep_c_spec; vm_compute;
  repeat f_equal; try (rewrite <- const_unfold; reflexivity).

(* ---------- 1. Le passage de reveil, cas concrets (enonces ecrits par generer_reveil.py) ---------- *)

(* c = 6, L = [2, 1], j = 0, g = 0, F = 0,1,2^5,a (decalage 6) : 276 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^3 0 1^3 0 1^2 0 1^2 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g0_L21 W n r :
  retour_g W 6 [2;1]%nat 0 0 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 275. Qed.

(* c = 6, L = [2, 1], j = 0, g = 1, F = 0,1,2^5,a (decalage 6) : 279 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^3 0 1^3 0 1^2 0 1^3 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g1_L21 W n r :
  retour_g W 6 [2;1]%nat 0 1 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 278. Qed.

(* c = 6, L = [2, 1], j = 0, g = 2, F = 0,1,2^5,a (decalage 6) : 294 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^3 0 1^4 0 1^3 0 1^2 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g2_L21 W n r :
  retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 293. Qed.

(* c = 6, L = [2, 1], j = 0, g = 3, F = 0,1,2^5,a (decalage 6) : 297 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^3 0 1^4 0 1^3 0 1^3 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g3_L21 W n r :
  retour_g W 6 [2;1]%nat 0 3 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 296. Qed.

(* c = 6, L = [2, 1], j = 2, g = 2, F = 0,1,2^5,a (decalage 6) : 300 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^3 0 1^3 0 1^2 0 1^3 0 1^3 0 1^2 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g2_j2_L21 W n r :
  retour_g W 6 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 299. Qed.

(* c = 6, L = [], j = 0, g = 2, F = 0,1,2^5,a (decalage 6) : 279 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^4 0 1^3 0 1^2 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g2_Lvide W n r :
  retour_g W 6 []%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 278. Qed.

(* c = 6, L = [4], j = 0, g = 2, F = 0,1,2^5,a (decalage 6) : 294 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^2 0 1^2 0 1^4 0 1^3 0 1^2 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g2_L4 W n r :
  retour_g W 6 [4]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 293. Qed.

(* c = 6, L = [2, 1], j = 0, g = 2, F = 0,1,2^9,b (decalage 7) : 626 pas, 4 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^3 0 1^4 0 1^3 0 1^2 0 1^2 ; droite : 0 1^4 (0 1^6)^9 0 1^3 0 1^6 0 1^3 0 1^3 0^2 1^7 ; mur neuf : 2 uns. *)
Theorem reveil_c6_g2_L21_k9b_c7 W n r :
  retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat *> [0] *> [1]^^7 *> [0]^^4 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 7 [2;2;2;2;2;2;2;2;2;1;2;1;1;0]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 625. Qed.

(* c = 7, L = [3, 1, 2], j = 1, g = 1, F = 0,1,2^5,a (decalage 6) : 297 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^2 0 1^3 0 1^3 0 1^2 0 1^3 0 1^2 0 1^2 0^2 1^3 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c7_g1_L312 W n r :
  retour_g W 7 [3;1;2]%nat 1 1 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;0;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 296. Qed.

(* c = 7, L = [3, 1, 2], j = 1, g = 3, F = 0,1,2^5,a (decalage 6) : 319 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^2 0 1^3 0 1^3 0 1^2 0 1^3 0 1^3 0 1^3 0^2 1^3 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns. *)
Theorem reveil_c7_g3_L312 W n r :
  retour_g W 7 [3;1;2]%nat 1 3 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 318. Qed.

(* c = 2, L = [2, 1], j = 2, g = 2, F = 0,1,2^5,a (decalage 6) : 280 pas, 0 zeros lus a droite de la queue gelee.
   Gauche au retour (de W vers la tete) : 1^3 0^2 1^3 0 1^2 0 1^3 0 1^3 0 1^2 0 1^6 0 1^2 ; droite : 0 1^4 0 1^6 0 1^6 0 1^6 0 1^6 0 1^12 0 1^3 0 1^6 ; mur neuf : 2 uns.
   C'est la mort de c = 2 (carte F11) et le cas reel du passage 2 (R3 + F) : D(2, 2, 2) = rstack [2] puis le reliquat 1^6 0. *)
Theorem reveil_c2_g2_L21 W n r :
  retour_g W 2 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 279. Qed.

(* c = 2, L = [2, 1], j = 2, g = 2, F = 0,1,2^9,b (decalage 7) : 612 pas, 4 zeros lus a droite de la queue gelee. *)
Theorem reveil_c2_g2_L21_k9b_c7 W n r :
  retour_g W 2 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat *> [0] *> [1]^^7 *> [0]^^4 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 7 [2;2;2;2;2;2;2;2;2;1;2;1;1;0]%nat 0 (0 + n) r.
Proof. unfold retour_g, qz. calcul_fixe 611. Qed.

(* ---------- 2. Lecture du mur neuf : W 111 | 0 0 | rstack L' | D(c, j, g) | 1 1 ---------- *)

(* Le cas c = 6, g = 2, L = [2; 1] : D(6, 0, 2) = 1111 0 | 111 0 11 0 = mur_pont 0 puis rstack [2]. *)
Lemma mur_neuf_c6_g2_L21 W :
  W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1] =
  rstack [2] (mur_pont 0 (rstack [2;1]%nat (W <* [1;1;1] <* [0;0]))) <* [1;1].
Proof. reflexivity. Qed.

(* Le cas c = 2, g = 2, L = [2; 1] (passage 2 reel) : D(2, 2, 2) = rstack [2] puis le reliquat 1^6 0 (forme de FondReel3). *)
Lemma mur_neuf_c2_g2_L21 W :
  W <* [1;1;0;1;1;1;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1] =
  rstack [2;1;2]%nat (W <* [1;1;1] <* [0;0]) <* [1]^^6 <* [0] <* [1;1].
Proof. reflexivity. Qed.

(* Le cas c = 7, g = 1, L = [3; 1; 2] (calcul exact ; corrige la lecture de ARRET_F9.md, table 2b, qui donnait
   D(7, 1, 1) = rstack [2] | 0 0 | rstack [2]) : D(7, 1, 1) = 1 110 110 110 | 0 | 1110 : un chiffre gele 3 (rstack [3], 3 = j + 2),
   un 0 de plus (qui forme un `0 0` interieur avec le 0 du dernier 110), la piece 1110 (sommet de mur_pont,
   PlongeeK.traversee_1110), puis le mur neuf 1 1. *)
Lemma mur_neuf_c7_g1_L312 W :
  W <* [1;1;0;1;1;1;0;0;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;0;1;1;1] =
  rstack [3;1;2;3]%nat (W <* [1;1;1] <* [0;0]) <* [0] <* [0;1;1;1] <* [1;1].
Proof. reflexivity. Qed.

(* Le meme mur neuf, ecrit avec son `0 0` interieur apparent : B 0 0 1110 1 1 avec B = rstack [3;1;2] X 1 110 110 1 1. *)
Lemma mur_neuf_c7_g1_fond W :
  rstack [3;1;2;3]%nat (W <* [1;1;1] <* [0;0]) <* [0] <* [0;1;1;1] <* [1;1] =
  rstack [3;1;2]%nat (W <* [1;1;1] <* [0;0]) <* [1] <* [0;1;1] <* [0;1;1] <* [1;1] <* [0;0] <* [0;1;1;1] <* [1;1].
Proof. reflexivity. Qed.

(* ---------- 3. La famille prouvee reprend sur le mur neuf (F22 -> F18) ---------- *)

Lemma F1a_PM : PM [2;2;2;2;4;1]%nat 0.
Proof. unfold PM. apply PS_nz. repeat (apply nz_cons; split; [lia |]). constructor. Qed.

Lemma F1b_PM : PM [2;2;2;2;2;2;2;2;2;1;2;1;1;0]%nat 0.
Proof.
  unfold PM. apply (PS_intro [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat [O]).
  - repeat (apply nz_cons; split; [lia |]). constructor.
  - apply PR_sub, PS_nil.
  - intros _. discriminate.
Qed.

(* Depuis la collision, la machine atteint un retour PM de decalage 6 sur un mur de la grammaire posee sur le mur
   neuf, ou un debut de plongee sur un tel mur (le mur neuf grandit de 3 par retour : 2, 5, 8, ..., 101, ...). *)
Corollary reveil_c6_g2_L21_famille W n r : 4 <= n ->
  exists W' K, MurK (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) W' /\
    retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+ K /\
    ( (exists Ls' j' k', k' <= 4 /\ K = retour_g W' 6 Ls' j' (n - k') r /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros Hn.
  destruct (fermeture_pm_complete (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6
    ltac:(left; reflexivity) _ 0 (0 + n) r F1a_PM ltac:(lia)) as [W' [K [HW [HK Hres]]]].
  exists W', K. split; [exact HW |]. split.
  - eapply progress_trans; [apply reveil_c6_g2_L21 | exact HK].
  - rewrite Nat.add_0_l in Hres. exact Hres.
Qed.

Corollary reveil_c2_g2_L21_famille W n r : 4 <= n ->
  exists W' K, MurK (W <* [1;1;0;1;1;1;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) W' /\
    retour_g W 2 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+ K /\
    ( (exists Ls' j' k', k' <= 4 /\ K = retour_g W' 6 Ls' j' (n - k') r /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros Hn.
  destruct (fermeture_pm_complete (W <* [1;1;0;1;1;1;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6
    ltac:(left; reflexivity) _ 0 (0 + n) r F1a_PM ltac:(lia)) as [W' [K [HW [HK Hres]]]].
  exists W', K. split; [exact HW |]. split.
  - eapply progress_trans; [apply reveil_c2_g2_L21 | exact HK].
  - rewrite Nat.add_0_l in Hres. exact Hres.
Qed.

Corollary reveil_c6_g2_L21_k9b_c7_famille W n r : 4 <= n ->
  exists W' K, MurK (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) W' /\
    retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat *> [0] *> [1]^^7 *> [0]^^4 *> [0]^^n *> r) -->+ K /\
    ( (exists Ls' j' k', k' <= 4 /\ K = retour_g W' 7 Ls' j' (n - k') r /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros Hn.
  destruct (fermeture_pm_complete (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 7
    ltac:(right; left; reflexivity) _ 0 (0 + n) r F1b_PM ltac:(lia)) as [W' [K [HW [HK Hres]]]].
  exists W', K. split; [exact HW |]. split.
  - eapply progress_trans; [apply reveil_c6_g2_L21_k9b_c7 | exact HK].
  - rewrite Nat.add_0_l in Hres. exact Hres.
Qed.

(* ---------- 4. Les debris : plongee a travers `1111 0`, fond sur un `0 0` interieur ---------- *)

(* `1111 0` (lu de W vers la tete) est mur_pont 0 : le front de plongee le traverse et laisse 0 0 111
   (PlongeeK.traversee_pont, m = 0). Relu depuis le fond, 0 0 111 est le fragment de liste  0, 1  (bloc vide, chiffre 1)
   dont il etait la forme gelee. *)
Lemma traversee_1111_0 l r :
  l <* [1;1;1;1] <* [0] <{{A}} [1;0;0] *> r -->* l <{{A}} [1;0;0] *> [0;0;1;1;1] *> r.
Proof.
  assert (E : l <* [1;1;1;1] <* [0] = mur_pont 0 l) by reflexivity. rewrite E.
  fol (traversee_pont 0). fin.
Qed.

(* Fond sous le mur neuf de D(6, 0, 2) : le front (arrive au pied du mur neuf mange) traverse rstack [2], `1111 0`,
   la liste balayee L' et atteint le fond 0 0 ; le compteur de remontee a la liste  L' ++ [0; 1; 2]  (le fragment
   0, 1 est rendu) et une queue vide : la forme de Fond.fond_niveau (carte F4, puis jonction F5). *)
Theorem fond_D602 L' W R :
  rstack [2] (mur_pont 0 (rstack L' (W <* [1;1;1] <* [0;0]))) <{{A}} [1] *> [0;0] *> R -->+
  W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (L' ++ [O; 1%nat; 2]) *> R.
Proof.
  eapply evstep_progress_trans; [apply plongee_debris |].
  replace ([1] *> [0;0] *> blocks [2]%nat *> R) with ([1;0;0] *> blocks [2]%nat *> R) by reflexivity.
  eapply evstep_progress_trans; [apply (traversee_pont 0) |].
  replace ([1;0;0] *> [0] *> [1]^^(3 * 0) *> [0;1;1;1] *> blocks [2]%nat *> R)
    with ([1] *> [0;0] *> [0;0;1;1;1] *> blocks [2]%nat *> R) by reflexivity.
  eapply evstep_progress_trans; [apply plongee_debris |].
  eapply progress_evstep_trans; [apply fond_debris |].
  rewrite blocks_app_r. cbn [blocks blk lpow]. repeat rewrite Str_app_assoc. apply evstep_refl'. reflexivity.
Qed.

(* Fond sur le `0 0` interieur de D(7, 1, 1) : le front (au pied du mur neuf mange) traverse la piece 1110 et
   s'arrete sur le `0 0` (Fond.fond_debris) ; le compteur de remontee repart sur le mur  rstack L (W 111 0 0) 1 110 110 1 1
   avec la liste 1 :: ... (le debris 0 111 relu comme le chiffre 1) ; la liste L de R reste enfouie sous ce fond, et
   sera rendue par un fond ulterieur (Fond.plongee_debris, fond_debris) : second fond, moins profond. *)
Theorem fond_D7_interieur B r :
  B <* [0;0] <* [0;1;1;1] <{{A}} [1;0;0] *> r -->+ B {{A}}> [0;1;1;1;1] *> [0;1;1;1] *> r.
Proof.
  eapply evstep_progress_trans; [apply traversee_1110 |].
  replace ([1;0;0] *> [0;1;1;1] *> r) with ([1] *> [0;0] *> [0;1;1;1] *> r) by reflexivity.
  apply fond_debris.
Qed.

Corollary fond_D711 W r :
  rstack [3;1;2]%nat (W <* [1;1;1] <* [0;0]) <* [1] <* [0;1;1] <* [0;1;1] <* [1;1] <* [0;0] <* [0;1;1;1] <{{A}} [1;0;0] *> r -->+
  rstack [3;1;2]%nat (W <* [1;1;1] <* [0;0]) <* [1] <* [0;1;1] <* [0;1;1] <* [1;1] {{A}}> [0;1;1;1;1] *> [0;1;1;1] *> r.
Proof. apply fond_D7_interieur. Qed.

(* ---------- 5. L'enonce general (non demontre) ----------
   Pour L sans bloc vide, j, g <= 3 (c = 6 ; c = 7 et g impair ; c = 2 et g = 2), k et s quelconques :
     retour_g W c L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^z *> [0]^^n *> r) -->+
     retour_g (W <* [1;1;1] <* [0;0] <* ... rstack L ... <* D c j g <* [1;1]) cF F1 0 (e + n) r    avec pas F' 0 F1 0.
   Il demande un balayage de L (Regles.rsList, finale) et un passage `pas` abstrait sur F' avec la marque fusionnee
   1^7 : non ecrit. Les douze cas ci-dessus en sont des instances. *)
