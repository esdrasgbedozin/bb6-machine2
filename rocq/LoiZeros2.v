(* Machine 2 : la loi des zeros reformulee (seance Fable 16, 17 decembre 2026, Claude Fable 5.1).

   Mesure du matin (bb6/invariant/seance23/avant16-RESULTATS.md) : 14 retours reels de mort (fin d'une longue chaine de
   regles, passage 6) ont une lecture  retour_g W 6 [0; 1] 0 1 R  avec R commencant par 1 : LoiZeros.LoiZeros, qui
   quantifie sur TOUTES les decompositions (W c L j n R) du meme ruban, est donc FAUSSE sur la vraie trajectoire.
   Re-simulation de la seance 16 (bb6/invariant/seance24/RESULTATS-16.md) : ces lectures sont des LECTURES COURTES d'une
   vraie liste morte longue ([0; 1; 2; 2; 2; 2; 2; 2; 2; 2; 2; 1; 0; 1; 1] T0 c = 6 devant le ruban vide, par exemple) :
   la « queue » 1^6 de la lecture courte est le bloc 2 de la vraie liste, et la liste continue. Le meme ruban a aussi la
   lecture longue, qui a ses huit zeros (ou le ruban vide). Aucun mecanisme nouveau : une ambiguite de notation.

   Ce fichier :
   1. [LoiZeros2] : la loi reformulee, VRAIE sur toutes les lectures mortes des passages 2 a 6 (mesure) : tout retour
      au mur atteint dont la liste meurt sur place et qui a AU MOINS QUATRE zeros apres sa queue en a au moins huit.
      L'exception est exactement  n <= 3  : une lecture morte a moins de quatre zeros est une lecture courte (la queue
      est un bloc, la liste continue : lemmes [relecture_*] ci-dessous, egalites de rubans qui generalisent
      Collision6.collision_g0 a g3 a une queue de longueur quelconque), ou une collision en cours (Assemblage.Collision,
      g <= 3), jamais un compteur de l'invariant (InvCompteur exige n >= 4).
      LoiZeros_LoiZeros2 : l'ancienne loi implique la nouvelle (la reciproque est fausse sur la realite).
   2. [LecturesCourtes] : le fait mesure complementaire, nomme : toute lecture morte a n <= 3 zeros est suivie d'une
      suite d'au moins deux uns (le bloc ou la queue de la vraie liste). Avec [relecture_queue] cela re-lit le ruban comme
      un compteur plus long.
   3. [Naissance8b] : LoiZerosBudget.Naissance8 avec la meme premisse 4 <= n ; Naissance8b_LoiZeros2 et
      Naissance8_Naissance8b.
   4. Le pont vers les consommateurs : [LoiZeros2_retour8] : sous la loi, un retour mort a n >= 4 EST (egalite de
      configurations) un retour_g a exactement huit zeros devant un contexte R' ; mort_bloc_vide_ctx8 (LoiZeros.v)
      s'applique alors avec n = 8 ([mort_bloc_vide_loi2]).

   Aucune definition validee n'est modifiee ; aucun Axiom, aucun Admitted. Miroir Python : bb6/invariant/seance24/morts2.py. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee DefsK Jonction Budget Collision6 Assemblage CtxNaissance LoiZeros LoiZerosBudget.

(* ---------- 1. La loi reformulee ---------- *)
Definition LoiZeros2 : Prop :=
  forall W c L j n R, c0 -->* retour_g W c L j n R -> mort1 L -> 4 <= n -> exists R', [0]^^n *> R = [0]^^8 *> R'.

Theorem LoiZeros_LoiZeros2 : LoiZeros -> LoiZeros2.
Proof. intros H W c L j n R Hr Hm _. exact (H W c L j n R Hr Hm). Qed.

(* ---------- 2. Les lectures courtes : la queue est un bloc, la liste continue ----------
   Egalites de rubans (aucun pas de machine). Un retour de decalage 6 dont la queue 1^(6+3j) est suivie de g <= 3 zeros
   puis d'une suite 1^x : le ruban EST le retour de la liste  L ++ [j + 2] ++ 0^(g - 1)  dont la queue est 1^x.
   Collision6.collision_g0 a g3 sont le cas x = 6 ; ici x = c' + 3 j' quelconque (c' = 6, 7 ou 2 dans la realite). *)
Lemma relecture_g0 W L j m n' R' :
  retour_g W 6 L j 0 ([1]^^(3 * m) *> [0]^^n' *> R') = retour_g W 6 L (j + m) n' R'.
Proof.
  unfold retour_g, qz. cbn [lpow]. replace ([] *> ([1]^^(3 * m) *> [0]^^n' *> R')) with ([1]^^(3 * m) *> [0]^^n' *> R') by reflexivity.
  rewrite ones_merge. replace (6 + 3 * j + 3 * m) with (6 + 3 * (j + m)) by lia. reflexivity.
Qed.

Lemma relecture_g1 W L j c' j' n' R' :
  retour_g W 6 L j 1 ([1]^^(c' + 3 * j') *> [0]^^n' *> R') = retour_g W c' (L ++ [j + 2]) j' n' R'.
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons. replace (3 * (j + 2)) with (6 + 3 * j) by lia.
  cbn [blocks lpow]. reflexivity.
Qed.

Lemma relecture_g2 W L j c' j' n' R' :
  retour_g W 6 L j 2 ([1]^^(c' + 3 * j') *> [0]^^n' *> R') = retour_g W c' (L ++ [j + 2; O]) j' n' R'.
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons, blocks_cons. replace (3 * (j + 2)) with (6 + 3 * j) by lia.
  cbn [blocks lpow]. reflexivity.
Qed.

Lemma relecture_g3 W L j c' j' n' R' :
  retour_g W 6 L j 3 ([1]^^(c' + 3 * j') *> [0]^^n' *> R') = retour_g W c' (L ++ [j + 2; O; O]) j' n' R'.
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons, blocks_cons, blocks_cons.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia. cbn [blocks lpow]. reflexivity.
Qed.

(* La relecture d'un retour mort (bloc vide en tete) reste un retour mort : la liste longue meurt aussi par son bloc vide.
   La liste [1; 0] fait exception : sa relecture  [1; 0; j + 2]  est une liste vivante (fusion 1 0 x, DefsK.fusion_10_k_g) :
   une lecture courte « morte » peut cacher un compteur vivant. *)
Lemma mort1_bloc_vide_app Y X : mort1 (O :: Y ++ X).
Proof. right. exists (Y ++ X). reflexivity. Qed.

(* Le fait mesure complementaire (bb6/invariant/seance24/RESULTATS-16.md) : toute lecture morte a n <= 3 zeros est suivie
   d'une suite d'au moins deux uns. Hypothese nommee, jamais prouvee ; aucun theoreme ne l'utilise ici. *)
Definition LecturesCourtes : Prop :=
  forall W c L j n R, c0 -->* retour_g W c L j n R -> mort1 L -> n <= 3 ->
  c = 6 /\ exists x R'', 2 <= x /\ R = [1]^^x *> [0] *> R''.

(* ---------- 3. La naissance a huit zeros, avec la meme premisse ---------- *)
Definition Naissance8b : Prop :=
  forall W c L j n R, c0 -->* retour_g W c L j n R -> mort1 L -> 4 <= n ->
  exists W0 L0 j0 n0 R0 p a, chaineAC p a L0 j0 L j /\ 8 + 4 * a <= n0 /\
    c0 -->* retour_g W0 c L0 j0 n0 R0 /\ W = W0 <* [1]^^(3 * p) /\ [0]^^n *> R = [0]^^(n0 - 4 * a) *> R0.

Theorem Naissance8_Naissance8b : Naissance8 -> Naissance8b.
Proof. intros H W c L j n R Hr Hm _. exact (H W c L j n R Hr Hm). Qed.

Theorem Naissance8b_LoiZeros2 : Naissance8b -> LoiZeros2.
Proof.
  intros HN W c L j n R Hr Hm Hn.
  destruct (HN W c L j n R Hr Hm Hn) as [W0 [L0 [j0 [n0 [R0 [p [a [_ [Hn0 [_ [_ E]]]]]]]]]]].
  exists ([0]^^(n0 - 4 * a - 8) *> R0). rewrite E, zeros_add. f_equal. f_equal. lia.
Qed.

(* ---------- 4. Le pont vers les consommateurs : un retour mort a n >= 4 est un retour a huit zeros ---------- *)
Lemma retour_g_zeros W c L j n R n' R' : [0]^^n *> R = [0]^^n' *> R' -> retour_g W c L j n R = retour_g W c L j n' R'.
Proof. intros E. unfold retour_g, qz. rewrite E. reflexivity. Qed.

Theorem LoiZeros2_retour8 : LoiZeros2 -> forall W c L j n R, c0 -->* retour_g W c L j n R -> mort1 L -> 4 <= n ->
  exists R', retour_g W c L j n R = retour_g W c L j 8 R'.
Proof.
  intros HL W c L j n R Hr Hm Hn. destruct (HL W c L j n R Hr Hm Hn) as [R' E].
  exists R'. exact (retour_g_zeros W c L j n R 8 R' E).
Qed.

(* La mort par bloc vide sous la loi reformulee : le ruban droit du debut de plongee est  1 0 0  puis un contexte CtxN8 0,
   des que le contexte R' derriere les huit zeros est CtxN8 0 (LoiZeros.mort_bloc_vide_ctx8 avec n = 8). *)
Theorem mort_bloc_vide_loi2 : LoiZeros2 -> forall W c (Hc : offset c) y1 Y' j n R, headok Y' ->
  Atteint8 1 c (O :: S y1 :: Y') j -> c0 -->* retour_g W c (O :: S y1 :: Y') j n R -> 4 <= n ->
  exists R', retour_g W c (O :: S y1 :: Y') j n R = retour_g W c (O :: S y1 :: Y') j 8 R' /\
    (CtxN8 0 R' -> exists r0, retour_g W c (O :: S y1 :: Y') j n R -->+ W <{{A}} [1;0;0] *> r0 /\ CtxN8 0 r0).
Proof.
  intros HL W c Hc y1 Y' j n R HY HA Hr Hn.
  assert (Hm : mort1 (O :: S y1 :: Y')) by (right; eexists; reflexivity).
  destruct (LoiZeros2_retour8 HL W c _ j n R Hr Hm Hn) as [R' E].
  exists R'. split; [exact E |]. intros HC. rewrite E.
  assert (H8 : CtxN8 (8 - 8) R') by (replace (8 - 8) with O by lia; exact HC).
  exact (mort_bloc_vide_ctx8 W c Hc y1 Y' j 8 R' HY HA ltac:(lia) H8).
Qed.

(* Depuis le ruban vide, la loi reformulee donne aussi la conclusion de LoiZeros pour tout compteur de l'invariant qui
   meurt (InvCompteur exige 4 <= n) : c'est la forme sous laquelle l'assemblage l'utilisera. *)
Corollary LoiZeros2_inv : LoiZeros2 -> forall W c L j n R, c0 -->* retour_g W c L j n R -> mort1 L -> 4 <= n ->
  exists R', [0]^^n *> R = [0]^^8 *> R' /\ retour_g W c L j n R = retour_g W c L j 8 R'.
Proof.
  intros HL W c L j n R Hr Hm Hn. destruct (HL W c L j n R Hr Hm Hn) as [R' E].
  exists R'. split; [exact E | exact (retour_g_zeros W c L j n R 8 R' E)].
Qed.

(* ---------- 5. Naissance8b sur une famille fixe : la famille figee8 (a = 1) ----------
   Mesure (bb6/invariant/seance23/avant16-RESULTATS.md) : dans la realite un niveau qui meurt est soit ne mort (q = 1,
   a = 0 : Naissance8b est alors LoiZeros2 a la naissance), soit ne d'un des trois departs fixes de Phi avec obstacle
   ([2; 0] c2 : a = 1 ; [2; 0; 1; 1] c6 : a = 1 ; [2; 3; 1; 0] c2 : a = 8, q = 12). Pour [2; 0] (PhiObstacle.phi_vide_12,
   81 niveaux morts sur 122) : un seul passage, regle B puis regle A (CtxNaissance.pas_20), donc a = 1 ; la mort [0; 1; 1]
   T0 c = 2 a n0 - 4 zeros, huit des que n0 >= 12 (mesure : n0 = 14 a 26, ou >= 40 ; mort a n = 10 au minimum). *)
Lemma pasA_20 : pasA [2; O] O [O; 1%nat; 1%nat] O.
Proof.
  change [2; O] with ([] ++ S (S O) :: O :: []). change [O; 1%nat; 1%nat] with ([] ++ O :: 1%nat :: [1%nat]).
  apply pasA_B; [constructor |]. cbn [bump fst snd]. change [1%nat] with ([] ++ [1%nat]). apply pasA_A. constructor.
Qed.

Lemma chaineAC_20 : chaineAC 1 1 [2; O] O [O; 1%nat; 1%nat] O.
Proof. exact (cAC_A 0 0 _ _ _ _ _ _ pasA_20 (cAC_0 _ _)). Qed.

(* Le niveau [2; 0] c = 2 ne avec n0 >= 12 zeros meurt en [0; 1; 1] T0 avec n0 - 4 >= 8 zeros : la conclusion de LoiZeros2
   pour cette mort, prouvee (LoiZerosBudget.loi_zeros_niveau). Ce que Naissance8b demande a ce depart : n0 >= 12. *)
Theorem figee8_loi2 W n0 R : 12 <= n0 ->
  retour_g W 2 [2; O] O n0 R -->* retour_g (W <* [1]^^3) 2 [O; 1%nat; 1%nat] O (n0 - 4) R /\
  exists R', [0]^^(n0 - 4) *> R = [0]^^8 *> R'.
Proof.
  intros Hn. assert (H := loi_zeros_niveau W 2 (or_intror (or_intror eq_refl)) 1 1 _ _ _ _ n0 R chaineAC_20 ltac:(lia)).
  replace (n0 - 4 * 1) with (n0 - 4) in H by lia. replace (3 * 1) with 3 in H by lia. exact H.
Qed.
