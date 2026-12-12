(* Machine 2 : la phase E2. Depuis le resultat de E1 (marque 3 = 1^10, liste L, queue Tj), le premier
   passage reecrit la marque en  1 110 110 11  et rend une configuration au retour au mur ordinaire
   (marque 1), dont le mur est  W 1 110 110 11  (la tete a avance de 9 cases). Les passages suivants
   sont des passages ordinaires ([passage], [fermeture]) : le mur n'est jamais lu. Apres 34 passages
   (1 special + 33 ordinaires) la tete a avance de 9 + 99 = 108 cases, et le mur se termine par
   1^(2 + 99) = 1^101 : c'est le compte observe au banc. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles.

(* La marque 3 lue vers la droite : 0 1^10 devient 1 (110)^3, puis la tete revient sur le 0 du
   premier bloc (meme forme que [marker] pour la marque 1). *)
Lemma marker3 l r : l {{A}}> [0] *> [1]^^10 *> [0;1] *> r -->* l <* [1] <* [0;1;1]^^3 <* [0] {{A}}> [0;1] *> r.
Proof. cbn [lpow]. execute. Qed.

Lemma marker3P l r : l {{A}}> [0] *> [1]^^10 *> [0;1] *> r -->+ l <* [1] <* [0;1;1]^^3 <* [0] {{A}}> [0;1] *> r.
Proof. cbn [lpow]. execute. Qed.

(* Le contexte gauche apres la marque 3, vu comme un mur suivi du 0 de la marque 1. *)
Definition mur3 (W : side) : side := W <* [1] <* [0;1;1]^^2 <* [1;1].

Lemma mur3_eq W : W <* [1] <* [0;1;1]^^3 = mur3 W <* [0].
Proof. reflexivity. Qed.

(* E2, premier passage, avec contexte droit explicite : la configuration produite par E1 effectue le
   passage pas L j L1 j1 et rend un retour au mur ordinaire, de mur  mur3 W = W 1 110 110 11 ; k <= 4
   zeros du contexte sont consommes (4 si le passage finit par la regle A, 0 sinon). *)
Theorem E2_g W c (Hc : offset c) L j L1 j1 n R : pas L j L1 j1 -> 4 <= n ->
  exists k, k <= 4 /\
  W {{A}}> [0] *> [1]^^10 *> blocks L *> qz c j n R -->+ retour_g (mur3 W) c L1 j1 (n - k) R.
Proof.
  intros Hp Hn. destruct (core_g c Hc L j L1 j1 Hp n R Hn) as [k [Hk Hcore]].
  exists k. split; [exact Hk |].
  destruct (offset_pos c Hc) as [c' Ec]. unfold qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape L (c' + 3 * j) ([0]^^n *> R) (pas_headok _ _ _ _ Hp)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply marker3P |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. fold (qz c j n R).
  fol (Hcore (W <* [1] <* [0;1;1]^^3)). rewrite mur3_eq. unfold retour_g. fin.
Qed.

(* Le cas const 0 (enonce d'origine). *)
Theorem E2 W c (Hc : offset c) L j L1 j1 : pas L j L1 j1 ->
  W {{A}}> [0] *> [1]^^10 *> blocks L *> queue c j -->+ retour (mur3 W) c L1 j1.
Proof.
  intros Hp. destruct (E2_g W c Hc L j L1 j1 4 (const 0) Hp (le_n 4)) as [k [_ H]].
  rewrite qz_const, retour_g_const_any in H. exact H.
Qed.

(* Enchainement E1 puis E2 avec contexte droit explicite : E1 ne consomme aucun zero, E2 en consomme
   k <= 4. *)
Corollary E1_E2_g W c (Hc : offset c) Z j Z1 j1 n R : pas Z j Z1 j1 -> 4 <= n ->
  exists k, k <= 4 /\
  retour_g W c (1%nat :: O :: 1%nat :: Z) j n R -->+ retour_g (mur3 (W <* [1;1;1])) c Z1 j1 (n - k) R.
Proof.
  intros Hp Hn. destruct (E2_g (W <* [1;1;1]) c Hc Z j Z1 j1 n R Hp Hn) as [k [Hk H2]].
  exists k. split; [exact Hk |]. eapply progress_trans.
  - apply E1_g; [exact Hc | exact (pas_headok _ _ _ _ Hp)].
  - exact H2.
Qed.

(* Enchainement E1 puis E2 : depuis un retour au mur de liste 1 0 1 Z, deux passages plus tard la
   machine est au retour au mur de mur  W 111 1 110 110 11  avec la liste pas(Z). *)
Corollary E1_E2 W c (Hc : offset c) Z j Z1 j1 : pas Z j Z1 j1 ->
  retour W c (1%nat :: O :: 1%nat :: Z) j -->+ retour (mur3 (W <* [1;1;1])) c Z1 j1.
Proof.
  intros Hp. destruct (E1_E2_g W c Hc Z j Z1 j1 4 (const 0) Hp (le_n 4)) as [k [_ H]].
  rewrite !retour_g_const_any in H. exact H.
Qed.

(* Le compte du banc : apres le passage special et n passages ordinaires, le mur est
   W 1 110 110 1^(2+3n). Pour n = 33 : 1^101, tete avancee de 9 + 99 = 108 cases. *)
Lemma mur3_croissance W n : mur3 W <* [1]^^(3 * n) = W <* [1] <* [0;1;1]^^2 <* [1]^^(2 + 3 * n).
Proof.
  unfold mur3. replace (2 + 3 * n) with (3 * n + 2) by lia. rewrite lpow_add.
  cbn [lpow]. repeat rewrite Str_app_assoc. reflexivity.
Qed.
