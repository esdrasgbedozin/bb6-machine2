(* Machine 2 : E1 suivie d'un bloc vide, liste  1 0 1 0 Z  avec toute queue j (carte F5 / F19).

   Mecanisme observe au traceur (9 decembre 2026, soir), puis prouve ici :
   - fusion (F19.fusion_10_g, x = 1) : la marque et le prefixe "1 0" fondent en la marque 3 :
       W 111 A> 0 1^10 0 0 r      (r = 1^(3y) blocks Y' qz pour Z = y :: Y', r = 1^(c+3j) 0^n R pour Z = []) ;
   - le pont ([pont_1010], 28 pas, la tete ne lit que 0 1^10 0 0) : la marque 3 suivie d'un bloc vide est
     absorbee par le mur sous la forme  1110 1110  et la tete repart en A sur une marque  0 1111 :
       W 111 1110 1110 A> 0 1111 r ;
   - si Z = y :: Y', la marque 1111 et le bloc y fondent en la marque generalisee 1^(3 (y+1) + 1) devant Y' :
     c'est l'entree du passage E2 generalise (F19.E2k_g) ; si Y' est sans bloc vide, la regle A donne
       retour_g (mur_k y (W 111 1110 1110)) c (Y' ++ [j]) 0 (n - k') R    ([passage_1010], k' <= 4) ;
   - si Z = [], la marque 1^(4 + c + 3j) suivie de quatre zeros est une queue d'un autre decalage
     (4 + c + 3j = c' + 3j') : F19Vide.marque_queue donne un debut de plongee sur le mur W 111 1110 1110,
     puis la tete traverse 1110 1110 ([traversee_1010], 36 pas, trois cases lues a droite) : debut de
     plongee sur le mur W 111, ruban droit  1 000 111 0 111 0 1^(3j') 0 1^c' 0^(n-4) R
     ([fin_niveau_1010_j_g], tout j, trois decalages ; pour j = 0 on retrouve F19Vide.fin_niveau_1010_*_g).
   Non couvert : Z = y :: Y' avec un bloc vide dans Y' (la marque generalisee suivie d'un bloc vide,
   meme obstacle que F19). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 Plongee Niveau PM F19 F19Vide.

(* ---------- Le pont : marque 3 suivie d'un bloc vide ---------- *)
Lemma pont_1010 l r :
  l {{A}}> [0] *> [1]^^10 *> [0;0] *> r -->* l <* [0;1;1;1] <* [0;1;1;1] {{A}}> [0;1;1;1;1] *> r.
Proof. cbn [lpow]. execute. Qed.

(* Le mur apres le pont : W 111 1110 1110 (lu du mur vers la tete). *)
Definition mur1010 (W : side) : side := W <* [1;1;1] <* [0;1;1;1] <* [0;1;1;1].

(* Depuis le retour au mur de liste 1 0 1 0 y Y' : fusion puis pont ; la tete est en A devant la marque
   generalisee 1^(3 (y+1) + 1) suivie des blocs de Y' et de la queue. *)
Lemma pont_1010_g W c y Y' j n R :
  retour_g W c (1%nat :: O :: 1%nat :: O :: y :: Y') j n R -->+
  mur1010 W {{A}}> [0] *> [1]^^(3 * S y + 1) *> blocks Y' *> qz c j n R.
Proof.
  eapply progress_evstep_trans; [apply (fusion_10_g W c 1 (O :: y :: Y') j n R) |].
  rewrite blocks_cons, blocks_cons. replace (3 * S (S 1) + 1) with 10 by lia.
  replace (3 * 0) with O by lia. cbn [lpow].
  replace (3 * S y + 1) with (4 + 3 * y) by lia. rewrite lpow_add. repeat rewrite Str_app_assoc.
  replace ([0] *> [1]^^10 *> [0] *> [] *> [0] *> [1]^^(3 * y) *> blocks Y' *> qz c j n R)
    with ([0] *> [1]^^10 *> [0;0] *> [1]^^(3 * y) *> blocks Y' *> qz c j n R) by reflexivity.
  fol pont_1010. unfold mur1010. fin.
Qed.

(* ---------- Z = y :: Y' avec Y' sans bloc vide : retour au mur ordinaire ---------- *)
Theorem passage_1010 W c (Hc : offset c) y Y' j n R : nz Y' -> 4 <= n ->
  exists k', k' <= 4 /\
  retour_g W c (1%nat :: O :: 1%nat :: O :: y :: Y') j n R -->+
  retour_g (mur_k y (mur1010 W)) c (Y' ++ [j]) O (n - k') R.
Proof.
  intros HY Hn.
  destruct (E2k_g (mur1010 W) c Hc y Y' j (Y' ++ [j]) O n R (pas_A Y' j HY) Hn) as [k' [Hk H2]].
  exists k'. split; [exact Hk |]. eapply progress_trans; [apply pont_1010_g | exact H2].
Qed.

(* ---------- Z = [] : la liste [1; 0; 1; 0] avec toute queue j mene a un debut de plongee ---------- *)

(* Le front de plongee traverse 1110 1110 : trois cases lues a droite, 36 pas. *)
Lemma traversee_1010 l r :
  l <* [0;1;1;1] <* [0;1;1;1] <{{A}} [1;0;0;0] *> r -->* l <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0] *> r.
Proof. execute. Qed.

(* 4 + c + 3j est une queue d'un autre decalage. *)
Lemma quatre_offset c (Hc : offset c) j : exists c' j', offset c' /\ 4 + (c + 3 * j) = c' + 3 * j'.
Proof.
  destruct Hc as [E | [E | E]]; subst c.
  - exists 7, (S j). split; [right; left; reflexivity | lia].
  - exists 2, (S (S (S j))). split; [right; right; reflexivity | lia].
  - exists 6, j. split; [left; reflexivity | lia].
Qed.

Theorem fin_niveau_1010_j_g W c (Hc : offset c) j n R : 4 <= n ->
  exists c' j', offset c' /\
  retour_g W c [1%nat; O; 1%nat; O] j n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. destruct (quatre_offset c Hc j) as [c' [j' [Hc' E]]]. exists c', j'. split; [exact Hc' |].
  eapply progress_evstep_trans; [apply (fusion_10_g W c 1 [O] j n R) |].
  rewrite blocks_cons. replace (3 * S (S 1) + 1) with 10 by lia. replace (3 * 0) with O by lia.
  cbn [blocks lpow]. unfold qz. repeat rewrite Str_app_assoc.
  replace ([0] *> [1]^^10 *> [0] *> [] *> [] *> [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0] *> [1]^^10 *> [0;0] *> [1]^^(c + 3 * j) *> [0]^^n *> R) by reflexivity.
  fol pont_1010.
  replace ([0;1;1;1;1] *> [1]^^(c + 3 * j) *> [0]^^n *> R)
    with ([0] *> [1]^^(4 + (c + 3 * j)) *> [0]^^n *> R)
    by (rewrite lpow_add; repeat rewrite Str_app_assoc; reflexivity).
  rewrite E, (zeros4 n R Hn).
  fol (marque_queue c' Hc' j').
  fol traversee_1010. fin.
Qed.

Corollary fin_niveau_1010_j_plongee W c (Hc : offset c) j n R : 4 <= n ->
  exists K, retour_g W c [1%nat; O; 1%nat; O] j n R -->+ K /\ plongee_depuis (W <* [1;1;1]) K.
Proof.
  intros Hn. destruct (fin_niveau_1010_j_g W c Hc j n R Hn) as [c' [j' [_ H]]].
  eexists. split; [exact H | eexists; reflexivity].
Qed.
