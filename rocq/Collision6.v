(* Machine 2 : collision avec un reliquat isole 1^6, decalage c = 6 (carte, ligne F7), premiere brique.
   Retour au mur  W {{A}}> 0 1111 blocks Ls 0 1^(6+3j) 0^g 1^6 0^n R  avec un trou de g zeros (g <= 3) :
   la configuration EST, sans aucun pas de machine, un retour au mur de decalage 6 :
   - g = 0 : liste Ls, queue T(j+2) ;
   - g = 1 : liste Ls ++ [j+2], queue T0 ;
   - g = 2 : liste Ls ++ [j+2; 0], queue T0 ;
   - g = 3 : liste Ls ++ [j+2; 0; 0], queue T0 (deux blocs vides consecutifs).
   Le reliquat est lu comme des chiffres : le retour dans le moule est alors une question de listes
   (relation [pas]) : voir README.md, "Ce qui n'est pas prouve". *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles.

Lemma ones_merge a b (X : side) : [1]^^a *> [1]^^b *> X = [1]^^(a + b) *> X.
Proof. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

Theorem collision_g0 W Ls j n R :
  retour_g W 6 Ls j 0 ([1]^^6 *> [0]^^n *> R) = retour_g W 6 Ls (j + 2) n R.
Proof.
  unfold retour_g, qz.
  replace ([0]^^0 *> ([1]^^6 *> [0]^^n *> R)) with ([1]^^6 *> [0]^^n *> R) by reflexivity.
  rewrite ones_merge. replace (6 + 3 * j + 6) with (6 + 3 * (j + 2)) by lia. reflexivity.
Qed.

Theorem collision_g1 W Ls j n R :
  retour_g W 6 Ls j 1 ([1]^^6 *> [0]^^n *> R) = retour_g W 6 (Ls ++ [j + 2]) 0 n R.
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia. replace (6 + 3 * 0) with 6 by lia. reflexivity.
Qed.

Theorem collision_g2 W Ls j n R :
  retour_g W 6 Ls j 2 ([1]^^6 *> [0]^^n *> R) = retour_g W 6 (Ls ++ [j + 2; O]) 0 n R.
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons, blocks_cons.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia. replace (6 + 3 * 0) with 6 by lia. reflexivity.
Qed.

Theorem collision_g3 W Ls j n R :
  retour_g W 6 Ls j 3 ([1]^^6 *> [0]^^n *> R) = retour_g W 6 (Ls ++ [j + 2; O; O]) 0 n R.
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons, blocks_cons, blocks_cons.
  replace (3 * (j + 2)) with (6 + 3 * j) by lia. replace (6 + 3 * 0) with 6 by lia. reflexivity.
Qed.
