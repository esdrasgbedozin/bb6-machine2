(* Machine 2 : reformulation parametree par la valeur k de la marque (session 1, 9 decembre 2026).

   Marque generalisee 1^(3k + 1), k >= 1 : k = 1 est la marque ordinaire (0 1111), k = 3 la marque de E2
   (0 1^10), k = x + 2 la marque fusionnee de F19. La configuration generale est

     retour_k W k c Ls j n R  =  W A> 0 1^(3k+1) blocks Ls 0 1^(c+3j) 0^n R

   et retour_k W 1 = retour_g W (reflexivite). Trois mecanismes, traces au banc (bb6/marque/banc_marque.py,
   k = 1 a 6) et au traceur (trace_k.py), puis prouves ici pour tout k :

   1. Passage (liste avec un pas) :  retour_k W (S m) c Ls j  -->+  retour_g (mur_k m W) c pas(Ls) ;
      le mur recoit 1 (110)^m 11 (c'est F19.E2k_g ; m = 0 redonne passage_g, mur_k 0 W = W 111).

   2. Bloc vide en tete, k = m + 2 >= 2 ([pont_k], 24 pas, la tete ne lit que 0 1^(3k+1) 0 0) :
        W A> 0 1^(3k+1) 0 0 r  -->+  W 1 (110)^m 1110 A> 0 1111 r.
      La marque et le bloc vide sont absorbes par le mur sous la forme  1 (110)^m 1110  (= mur_pont m W) et la
      tete repart en A sur une marque 1 devant le reste r. Selon la liste 0 :: Y :
        Y = []          : la marque 1 fusionne avec la queue (1^(4 + c + 3j), un autre decalage) : plongee sur
                          mur_pont m W (F19Vide.marque_queue) ;
        Y = (y+1) :: Y' : la marque 1 fusionne avec le bloc y+1 : marque y+2 devant Y'
                          (retour_k (mur_pont m W) (y+2) c Y' j) ;
        Y = 0 :: Y'     : les deux blocs vides sont absorbes : retour ordinaire  retour_g (mur_pont m W) c Y' j.
      Pour k = 1 (m + 2 n'existe pas) la machine plonge (Plongee.fin_niveau_bloc_vide_g) : c'est la seule
      difference entre k = 1 et k >= 2 constatee au banc (864 retours sur 1020 pour k >= 2, 0 pour k = 1).
      Exemple du banc : k = 2, liste [0; 0], T0 : pont (mur 11110), puis pas [] 0 = [0] T0 (mur + 111) :
      mur ajoute 11110111, avance 8, quatre zeros consommes.

   3. "1 0" en tete, k = m + 1 >= 1 ([fusion_10_k]) :
        W A> 0 1^(3k+1) 0 111 0 0 r  -->+  mur_k m W A> 0 1^7 r.
      La marque k et le prefixe "1 0" fusionnent : le mur recoit 1 (110)^m 11 (comme pour un passage) et la
      tete repart sur la marque 2 devant r. Pour 1 0 x X' : marque x + 2 devant X' ; pour [1; 0] : la marque
      fusionne avec la queue (1^(7 + c + 3j)) et la machine plonge sur mur_k m W. Le cas m = 0 est F19.fusion_10.

   Consequence : toute configuration  retour_k  se reduit, en une de ces etapes, a un retour_g (marque 1), a un
   retour_k de liste strictement plus courte, ou a un debut de plongee. La fermeture d'une famille de listes
   avec marque k s'obtient par recurrence sur la longueur de la liste (sessions suivantes, voir PLAN_K.md). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles E2 Plongee Niveau F19 F19Vide F1010.

(* ---------- La configuration generale ---------- *)
Definition retour_k (W : side) (k c : nat) (Ls : list nat) (j n : nat) (R : side) : Q * tape :=
  W {{A}}> [0] *> [1]^^(3 * k + 1) *> blocks Ls *> qz c j n R.

Lemma retour_k_1 W c Ls j n R : retour_k W 1 c Ls j n R = retour_g W c Ls j n R.
Proof. reflexivity. Qed.

(* k = 3 : la configuration produite par E1 (marque 1^10). *)
Lemma retour_k_3 W c Ls j n R : retour_k W 3 c Ls j n R = W {{A}}> [0] *> [1]^^10 *> blocks Ls *> qz c j n R.
Proof. reflexivity. Qed.

(* Le mur apres un passage avec la marque 1 : mur_k 0 W = W 111. *)
Lemma mur_k_0 W : mur_k 0 W = W <* [1;1;1].
Proof. reflexivity. Qed.

(* Formes des listes utilisees ici. *)
Lemma blocks_0 Y r : blocks (O :: Y) *> r = [0] *> blocks Y *> r.
Proof. rewrite blocks_cons. reflexivity. Qed.

Lemma blocks_10x x X' r : blocks (1%nat :: O :: x :: X') *> r = [0;1;1;1;0;0] *> [1]^^(3 * x) *> blocks X' *> r.
Proof. rewrite blocks_cons, blocks_cons, blocks_cons. reflexivity. Qed.

Lemma blocks_qz_shape Y c j n R : exists r, blocks Y *> qz c j n R = [0] *> r.
Proof.
  destruct Y as [|y Y].
  - exists ([1]^^(c + 3 * j) *> [0]^^n *> R). reflexivity.
  - exists ([1]^^(3 * y) *> blocks Y *> qz c j n R). rewrite blocks_cons. reflexivity.
Qed.

(* ---------- 1. Le passage avec la marque k ---------- *)
Theorem passage_k W c (Hc : offset c) m Ls j Ls' j' n R : pas Ls j Ls' j' -> 4 <= n ->
  exists k', k' <= 4 /\ retour_k W (S m) c Ls j n R -->+ retour_g (mur_k m W) c Ls' j' (n - k') R.
Proof. intros Hp Hn. exact (E2k_g W c Hc m Ls j Ls' j' n R Hp Hn). Qed.

(* k = 1 : l'enonce de Regles.passage_g, retrouve comme cas particulier. *)
Corollary passage_k_1 W c (Hc : offset c) Ls j Ls' j' n R : pas Ls j Ls' j' -> 4 <= n ->
  exists k', k' <= 4 /\ retour_g W c Ls j n R -->+ retour_g (W <* [1;1;1]) c Ls' j' (n - k') R.
Proof.
  intros Hp Hn. destruct (passage_k W c Hc 0 Ls j Ls' j' n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. rewrite retour_k_1, mur_k_0 in H. exact H.
Qed.

(* k = 3 : l'enonce de E2.E2_g (mur3 W = mur_k 2 W). *)
Corollary passage_k_3 W c (Hc : offset c) Ls j Ls' j' n R : pas Ls j Ls' j' -> 4 <= n ->
  exists k', k' <= 4 /\ W {{A}}> [0] *> [1]^^10 *> blocks Ls *> qz c j n R -->+ retour_g (mur3 W) c Ls' j' (n - k') R.
Proof.
  intros Hp Hn. destruct (passage_k W c Hc 2 Ls j Ls' j' n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. rewrite retour_k_3, mur_k_2 in H. exact H.
Qed.

(* ---------- 2. Bloc vide en tete avec la marque k >= 2 : le pont ---------- *)

(* Le mur apres l'absorption de la marque k = m + 2 et du bloc vide : W 1 (110)^m 1110. *)
Definition mur_pont (m : nat) (W : side) : side := W <* [1] <* [0;1;1]^^m <* [0;1;1;1].

(* mur_pont 1 (W 111) est le mur du pont de F1010 (W 111 1110 1110). *)
Lemma mur_pont_1 W : mur_pont 1 (W <* [1;1;1]) = mur1010 W.
Proof. reflexivity. Qed.

(* Le coeur du pont : apres le balayage B de la marque, la tete ne lit que les deux blocs 110 du sommet. *)
Lemma pont_k_core l r :
  l <* [0;1;1] <* [0;1;1] {{B}}> [1;0;0] *> r -->+ l <* [0;1;1;1] {{A}}> [0;1;1;1;1] *> r.
Proof. execute. Qed.

Theorem pont_k m l r :
  l {{A}}> [0] *> [1]^^(3 * S (S m) + 1) *> [0;0] *> r -->+ mur_pont m l {{A}}> [0;1;1;1;1] *> r.
Proof.
  rewrite lpow_add. rewrite Str_app_assoc.
  eapply evstep_progress_trans.
  - fol startA. apply rsB.
  - replace (l <* [1] <* [0;1;1]^^(S (S m))) with (l <* [1] <* [0;1;1]^^m <* [0;1;1] <* [0;1;1]) by eqs.
    replace ([1]^^1 *> [0;0] *> r) with ([1;0;0] *> r) by reflexivity.
    apply pont_k_core.
Qed.

(* k = 3 : le pont de F1010 (pont_1010), retrouve comme cas particulier. *)
Corollary pont_k_3 l r :
  l {{A}}> [0] *> [1]^^10 *> [0;0] *> r -->+ l <* [0;1;1;1] <* [0;1;1;1] {{A}}> [0;1;1;1;1] *> r.
Proof. exact (pont_k 1 l r). Qed.

(* Depuis la configuration generale, liste 0 :: Y : la forme du reste r depend de Y. *)
Theorem pont_k_g W m c Y j n R : exists r, blocks Y *> qz c j n R = [0] *> r /\
  retour_k W (S (S m)) c (O :: Y) j n R -->+ mur_pont m W {{A}}> [0;1;1;1;1] *> r.
Proof.
  destruct (blocks_qz_shape Y c j n R) as [r E]. exists r. split; [exact E |].
  unfold retour_k. rewrite blocks_0, E.
  replace ([0] *> [0] *> r) with ([0;0] *> r) by reflexivity. apply pont_k.
Qed.

(* Y = 0 :: Y' : les deux blocs vides sont absorbes, retour au mur ordinaire (marque 1) sur mur_pont m W. *)
Theorem pont_k_00 W m c Y' j n R :
  retour_k W (S (S m)) c (O :: O :: Y') j n R -->+ retour_g (mur_pont m W) c Y' j n R.
Proof.
  unfold retour_k, retour_g. rewrite blocks_0, blocks_0.
  replace ([0] *> [0] *> blocks Y' *> qz c j n R) with ([0;0] *> blocks Y' *> qz c j n R) by reflexivity.
  apply pont_k.
Qed.

(* Y = S y :: Y' : le bloc vide est absorbe, la marque 1 fusionne avec le bloc y + 1 : marque y + 2 devant Y'. *)
Theorem pont_k_bloc W m c y Y' j n R :
  retour_k W (S (S m)) c (O :: S y :: Y') j n R -->+ retour_k (mur_pont m W) (S (S y)) c Y' j n R.
Proof.
  unfold retour_k. rewrite blocks_0, blocks_cons.
  replace ([0] *> [0] *> [1]^^(3 * S y) *> blocks Y' *> qz c j n R)
    with ([0;0] *> [1]^^(3 * S y) *> blocks Y' *> qz c j n R) by reflexivity.
  eapply progress_evstep_trans; [apply pont_k |].
  replace (3 * S (S y) + 1) with (4 + 3 * S y) by lia. rewrite (lpow_add _ 4 (3 * S y) [1]).
  rewrite Str_app_assoc. apply evstep_refl'. reflexivity.
Qed.

(* Y = [] : la marque 1 fusionne avec la queue (1^(4 + c + 3j), un autre decalage) : debut de plongee sur
   mur_pont m W, ruban droit 1 000 1^(3j') 0 1^c' 0^(n-4) R  (quatre zeros lus, comme F1010.fin_niveau_1010_j_g). *)
Theorem pont_k_vide W m c (Hc : offset c) j n R : 4 <= n ->
  exists c' j', offset c' /\ 4 + (c + 3 * j) = c' + 3 * j' /\
  retour_k W (S (S m)) c [O] j n R -->+
  mur_pont m W <{{A}} [1;0;0;0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (quatre_offset c Hc j) as [c' [j' [Hc' E]]]. exists c', j'.
  split; [exact Hc' |]. split; [exact E |].
  unfold retour_k. rewrite blocks_0. cbn [blocks]. unfold qz.
  replace ([0] *> [] *> [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0;0] *> [1]^^(c + 3 * j) *> [0]^^n *> R) by reflexivity.
  eapply progress_evstep_trans; [apply pont_k |].
  replace ([0;1;1;1;1] *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0] *> [1]^^(4 + (c + 3 * j)) *> [0]^^n *> R)
    by (rewrite lpow_add; repeat rewrite Str_app_assoc; reflexivity).
  rewrite E, (zeros4 n R Hn).
  fol (marque_queue c' Hc' j'). fin.
Qed.

Corollary pont_k_vide_plongee W m c (Hc : offset c) j n R : 4 <= n ->
  exists K, retour_k W (S (S m)) c [O] j n R -->+ K /\ plongee_depuis (mur_pont m W) K.
Proof.
  intros Hn. destruct (pont_k_vide W m c Hc j n R Hn) as [c' [j' [_ [_ H]]]].
  eexists. split; [exact H | eexists; reflexivity].
Qed.

(* Enchainements : le pont puis ce que fait la marque obtenue. *)

(* 0 :: S y :: Y' avec Y' ayant un passage : retour ordinaire sur mur_k (S y) (mur_pont m W). *)
Theorem pont_k_bloc_passage W m c (Hc : offset c) y Y' j L1 j1 n R : pas Y' j L1 j1 -> 4 <= n ->
  exists k', k' <= 4 /\
  retour_k W (S (S m)) c (O :: S y :: Y') j n R -->+ retour_g (mur_k (S y) (mur_pont m W)) c L1 j1 (n - k') R.
Proof.
  intros Hp Hn. destruct (passage_k (mur_pont m W) c Hc (S y) Y' j L1 j1 n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. eapply progress_trans; [apply pont_k_bloc | exact H].
Qed.

(* 0 :: 0 :: Y' avec Y' ayant un passage : retour ordinaire sur mur_pont m W 111. *)
Theorem pont_k_00_passage W m c (Hc : offset c) Y' j L1 j1 n R : pas Y' j L1 j1 -> 4 <= n ->
  exists k', k' <= 4 /\
  retour_k W (S (S m)) c (O :: O :: Y') j n R -->+ retour_g (mur_pont m W <* [1;1;1]) c L1 j1 (n - k') R.
Proof.
  intros Hp Hn. destruct (passage_g (mur_pont m W) c Hc Y' j L1 j1 n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. eapply progress_trans; [apply pont_k_00 | exact H].
Qed.

(* 0 :: 0 :: 0 :: Y'' (Y'' sans bloc vide en tete) : le troisieme bloc vide, devant la marque 1, fait plonger
   sur mur_pont m W (Plongee.fin_niveau_bloc_vide_g). *)
Theorem pont_k_000 W m c (Hc : offset c) Y'' j n R : headok Y'' ->
  exists K, retour_k W (S (S m)) c (O :: O :: O :: Y'') j n R -->+ K /\ plongee_depuis (mur_pont m W) K.
Proof.
  intros HY. destruct (fin_niveau_bloc_vide_g (mur_pont m W) c Hc Y'' j n R HY) as [R' [_ H]].
  eexists. split; [eapply progress_trans; [apply pont_k_00 | exact H] |].
  exists ([0;0;1;1;1;1] *> [1] *> R'). reflexivity.
Qed.

(* ---------- 3. "1 0" en tete avec la marque k >= 1 : la fusion generalisee ---------- *)

(* Le coeur de la fusion : apres le balayage B de la marque, la tete ne lit que le bloc 110 du sommet. *)
Lemma fusion_10_core l r :
  l <* [0;1;1] {{B}}> [1;0;1;1;1;0;0] *> r -->+ l <* [1;1] {{A}}> [0] *> [1]^^7 *> r.
Proof. cbn [lpow]. execute. Qed.

Theorem fusion_10_k m l r :
  l {{A}}> [0] *> [1]^^(3 * S m + 1) *> [0;1;1;1;0;0] *> r -->+ mur_k m l {{A}}> [0] *> [1]^^7 *> r.
Proof.
  rewrite lpow_add. rewrite Str_app_assoc.
  eapply evstep_progress_trans.
  - fol startA. apply rsB.
  - replace (l <* [1] <* [0;1;1]^^(S m)) with (l <* [1] <* [0;1;1]^^m <* [0;1;1]) by eqs.
    replace ([1]^^1 *> [0;1;1;1;0;0] *> r) with ([1;0;1;1;1;0;0] *> r) by reflexivity.
    apply fusion_10_core.
Qed.

(* k = 1 : F19.fusion_10 retrouve comme cas particulier (mur_k 0 l = l 111). *)
Corollary fusion_10_k_1 l r :
  l {{A}}> [0;1;1;1;1;0;1;1;1;0;0] *> r -->+ l <* [1;1;1] {{A}}> [0] *> [1]^^7 *> r.
Proof. exact (fusion_10_k 0 l r). Qed.

(* Depuis la configuration generale, liste 1 0 x X' : marque x + 2 devant X', sur le mur mur_k m W. *)
Theorem fusion_10_k_g W m c x X' j n R :
  retour_k W (S m) c (1%nat :: O :: x :: X') j n R -->+ retour_k (mur_k m W) (S (S x)) c X' j n R.
Proof.
  unfold retour_k. rewrite blocks_10x.
  eapply progress_evstep_trans; [apply fusion_10_k |].
  replace (3 * S (S x) + 1) with (7 + 3 * x) by lia. rewrite (lpow_add _ 7 (3 * x) [1]).
  rewrite Str_app_assoc. apply evstep_refl'. reflexivity.
Qed.

(* 1 0 x X' avec X' ayant un passage : retour ordinaire sur mur_k (S x) (mur_k m W) (F19_passage pour m = 0). *)
Theorem fusion_10_k_passage W m c (Hc : offset c) x X' j L1 j1 n R : pas X' j L1 j1 -> 4 <= n ->
  exists k', k' <= 4 /\
  retour_k W (S m) c (1%nat :: O :: x :: X') j n R -->+ retour_g (mur_k (S x) (mur_k m W)) c L1 j1 (n - k') R.
Proof.
  intros Hp Hn. destruct (passage_k (mur_k m W) c Hc (S x) X' j L1 j1 n R Hp Hn) as [k' [Hk H]].
  exists k'. split; [exact Hk |]. eapply progress_trans; [apply fusion_10_k_g | exact H].
Qed.

(* Liste [1; 0] : la marque fusionne avec la queue (1^(7 + c + 3j), un autre decalage) : debut de plongee sur
   mur_k m W (F19Vide.fin_niveau_10_j_g pour m = 0). *)
Theorem fusion_10_k_vide W m c (Hc : offset c) j n R : 4 <= n ->
  exists c' j', offset c' /\ 7 + (c + 3 * j) = c' + 3 * j' /\
  retour_k W (S m) c [1%nat; O] j n R -->+
  mur_k m W <{{A}} [1;0;0;0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (sept_offset c Hc j) as [c' [j' [Hc' E]]]. exists c', j'.
  split; [exact Hc' |]. split; [exact E |].
  unfold retour_k. rewrite blocks_cons, blocks_0. cbn [blocks]. unfold qz.
  replace (3 * 1) with 3 by lia. cbn [lpow].
  replace ([0] *> ([1] ++ [1] ++ [1] ++ []) *> [0] *> [] *> [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0;1;1;1;0;0] *> [1]^^(c + 3 * j) *> [0]^^n *> R) by reflexivity.
  eapply progress_evstep_trans; [apply fusion_10_k |].
  replace ([0] *> [1]^^7 *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0] *> [1]^^(7 + (c + 3 * j)) *> [0]^^n *> R)
    by (rewrite lpow_add; repeat rewrite Str_app_assoc; reflexivity).
  rewrite E, (zeros4 n R Hn).
  fol (marque_queue c' Hc' j'). fin.
Qed.

Corollary fusion_10_k_vide_plongee W m c (Hc : offset c) j n R : 4 <= n ->
  exists K, retour_k W (S m) c [1%nat; O] j n R -->+ K /\ plongee_depuis (mur_k m W) K.
Proof.
  intros Hn. destruct (fusion_10_k_vide W m c Hc j n R Hn) as [c' [j' [_ [_ H]]]].
  eexists. split; [exact H | eexists; reflexivity].
Qed.

(* ---------- Les enonces anciens comme cas k = 1 ou k = 3 ---------- *)

(* F19.fusion_10_g : m = 0. *)
Corollary fusion_10_g_k1 W c x X' j n R :
  retour_g W c (1%nat :: O :: x :: X') j n R -->+
  W <* [1;1;1] {{A}}> [0] *> [1]^^(3 * S (S x) + 1) *> blocks X' *> qz c j n R.
Proof. exact (fusion_10_k_g W 0 c x X' j n R). Qed.

(* F1010.pont_1010_g : fusion (m = 0, x = 1) puis pont (marque 3 = S (S 1)) ; mur_pont 1 (W 111) = mur1010 W. *)
Corollary pont_1010_g_k W c y Y' j n R :
  retour_g W c (1%nat :: O :: 1%nat :: O :: y :: Y') j n R -->+
  mur1010 W {{A}}> [0] *> [1]^^(3 * S y + 1) *> blocks Y' *> qz c j n R.
Proof.
  rewrite <- (retour_k_1 W c _ j n R).
  eapply progress_trans; [apply (fusion_10_k_g W 0 c 1 (O :: y :: Y') j n R) |].
  rewrite mur_k_0.
  destruct y as [|y].
  - (* y = 0 : liste 0 :: 0 :: Y', retour ordinaire *)
    eapply progress_evstep_trans; [apply pont_k_00 |]. rewrite mur_pont_1. apply evstep_refl'. reflexivity.
  - eapply progress_evstep_trans; [apply pont_k_bloc |]. rewrite mur_pont_1. apply evstep_refl'. reflexivity.
Qed.
