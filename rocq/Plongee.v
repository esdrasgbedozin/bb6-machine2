(* Machine 2 : fins de niveau et debut de plongee.
   Une plongee : la tete, en etat A sur le dernier 1 du mur avec un 1 a sa droite, mange le mur vers la
   gauche a raison de 3 pas par case (cycle A-F-C), en laissant des 0. C'est le lemme [eat] de Regles.v ;
   on le reenonce ici avec le compte exact des pas (relation ->> de busycoq).
   Deux fins de niveau atteignent ce debut de plongee :
   - une liste qui commence par un bloc vide (troisieme sortie de [fermeture]) : 19 pas ;
   - la liste [1; 0] avec T0 (ce que donne l'enchainement E1, E2 sur 1 0 1 1 T0) : 143 pas pour c = 6,
     135 pour c = 7, 117 pour c = 2. C'est la seule liste sans regle que le moule peut produire au
     niveau superieur (voir Niveau.v) ; elle n'apparait qu'avec j = 0. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles.

(* ---------- Debut de plongee et plongee ---------- *)

(* Debut de plongee : tete en A sur le sommet du mur l <* [1]^^n <* [1] (que des 1), un 1 a droite. *)
Definition debut_plongee (l : side) (n : nat) (r : side) : Q * tape :=
  l <* [1]^^n <* [1] <{{A}} [1] *> r.

(* Un pas de plongee : 3 pas de machine, une case de mur mangee. *)
Lemma plongee1 l r : l <* [1] <{{A}} [1] *> r -[tm]->> 3 / l <{{A}} [1;0] *> r.
Proof.
  eapply multistep_S; [prove_step | simpl_tape].
  eapply multistep_S; [prove_step | simpl_tape].
  eapply multistep_S; [prove_step | simpl_tape].
  apply multistep_0.
Qed.

(* La plongee complete sur un mur de n + 1 uns : 3 (n + 1) pas, le mur devient des 0. *)
Theorem plongee n : forall l r,
  debut_plongee l n r -[tm]->> (3 * S n) / l <{{A}} [1] *> [0]^^(S n) *> r.
Proof.
  induction n as [|n IH]; intros l r; unfold debut_plongee in *.
  - cbn [lpow]. replace (3 * 1) with 3 by lia.
    replace (l <* [] <* [1]) with (l <* [1]) by reflexivity. apply plongee1.
  - replace (3 * S (S n)) with (3 + 3 * S n) by lia.
    replace ([0]^^(S (S n)) *> r) with ([0]^^(S n) *> [0] *> r)
      by (cbn [lpow]; repeat rewrite Str_app_assoc; cbn; rewrite sh0; reflexivity).
    eapply multistep_trans.
    + cbn [lpow]. rewrite Str_app_assoc. apply plongee1.
    + change ([1;0] *> r) with ([1] *> [0] *> r). apply IH.
Qed.

(* Version "finit par atteindre" (sans compte) du meme enonce : c'est [eat]. *)
Corollary plongee_evstep n l r : debut_plongee l n r -->* l <{{A}} [1] *> [0]^^(S n) *> r.
Proof. apply eat. Qed.

(* ---------- Fin de niveau 1 : liste commencant par un bloc vide ---------- *)

(* Depuis le retour au mur avec  0 1111 0 0 1^(m+1) ..., 19 pas suffisent pour que la tete arrive en A
   sur le sommet du mur, avec un 1 a sa droite : debut de plongee. Le mur W n'est jamais lu avant. *)
Lemma bloc_vide_tete l m r :
  l {{A}}> [0;1;1;1;1;0;0] *> [1]^^(S m) *> r -->+ l <{{A}} [1;0;0;1;1;1;1] *> [1]^^(S m) *> r.
Proof. cbn [lpow]. execute. Qed.

(* Avec contexte droit explicite : aucun zero du contexte n'est lu (n quelconque). *)
Theorem fin_niveau_bloc_vide_g W c (Hc : offset c) Y j n R : headok Y ->
  exists R', blocks Y *> qz c j n R = [0;1] *> R' /\
    retour_g W c (O :: Y) j n R -->+ W <{{A}} [1;0;0;1;1;1;1] *> [1] *> R'.
Proof.
  intros HY. destruct (offset_pos c Hc) as [c' Ec]. unfold retour_g, qz.
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape Y (c' + 3 * j) ([0]^^n *> R) HY) as [R' E]. exists R'. split; [exact E |].
  rewrite blocks_cons, E.
  replace ([0;1;1;1;1] *> [0] *> [1]^^(3 * 0) *> [0;1] *> R') with ([0;1;1;1;1;0;0] *> [1]^^(S 0) *> R') by reflexivity.
  apply bloc_vide_tete.
Qed.

Theorem fin_niveau_bloc_vide W c (Hc : offset c) Y j : headok Y ->
  exists R, blocks Y *> queue c j = [0;1] *> R /\
    retour W c (O :: Y) j -->+ W <{{A}} [1;0;0;1;1;1;1] *> [1] *> R.
Proof.
  intros HY. destruct (fin_niveau_bloc_vide_g W c Hc Y j 4 (const 0) HY) as [R [E H]].
  exists R. rewrite qz_const in E. rewrite retour_g_const in H. auto.
Qed.

(* Enchainement avec contexte droit explicite. *)
Corollary bloc_vide_plongee_g W0 n c (Hc : offset c) Y j m R : headok Y ->
  exists R', retour_g (W0 <* [1]^^n <* [1]) c (O :: Y) j m R -->+
            W0 <{{A}} [1] *> [0]^^(S n) *> [0;0;1;1;1;1;1] *> R'.
Proof.
  intros HY. destruct (fin_niveau_bloc_vide_g (W0 <* [1]^^n <* [1]) c Hc Y j m R HY) as [R' [_ Hr]].
  exists R'. eapply progress_evstep_trans; [exact Hr |].
  apply (plongee_evstep n W0 ([0;0;1;1;1;1;1] *> R')).
Qed.

(* Enchainement : fin de niveau par bloc vide, puis plongee a travers un mur de n + 1 uns. *)
Corollary bloc_vide_plongee W0 n c (Hc : offset c) Y j : headok Y ->
  exists R, retour (W0 <* [1]^^n <* [1]) c (O :: Y) j -->+
            W0 <{{A}} [1] *> [0]^^(S n) *> [0;0;1;1;1;1;1] *> R.
Proof.
  intros HY. destruct (fin_niveau_bloc_vide (W0 <* [1]^^n <* [1]) c Hc Y j HY) as [R [_ Hr]].
  exists R. eapply progress_evstep_trans; [exact Hr |].
  apply (plongee_evstep n W0 ([0;0;1;1;1;1;1] *> R)).
Qed.

(* ---------- Fin de niveau 2 : la liste [1; 0] avec T0 (c = 6) ---------- *)

(* C'est la liste que produit E1 puis E2 sur 1 0 1 1 T0 (exemple du niveau 3) : 1 T0 -> 1 0 T0,
   puis aucune regle. En 143 pas la tete arrive au debut de plongee. *)
(* Avec contexte droit explicite : exactement quatre zeros sont lus (traceur, et c'est ce que
   demande [execute]) ; ils deviennent  0 1^7  a la fin. *)
Theorem fin_niveau_10_g W n R : 4 <= n ->
  retour_g W 6 [1%nat; O] O n R -->+ W <{{A}} [1;0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. unfold retour_g. rewrite (qz_4 6 0 n R Hn). replace (6 + 3 * 0) with 6 by lia.
  cbn [blocks blk lpow]. execute.
Qed.

Theorem fin_niveau_10 W :
  retour W 6 [1%nat; O] O -->+ W <{{A}} [1;0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> const 0.
Proof.
  pose proof (fin_niveau_10_g W 4 (const 0) (le_n 4)) as H.
  rewrite retour_g_const_any in H. replace (4 - 4) with O in H by lia. rewrite zeros_const in H. exact H.
Qed.

Corollary fin_niveau_10_plongee W0 n :
  retour (W0 <* [1]^^n <* [1]) 6 [1%nat; O] O -->+
  W0 <{{A}} [1] *> [0]^^(S n) *> [0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> const 0.
Proof.
  eapply progress_evstep_trans; [apply fin_niveau_10 |].
  apply (plongee_evstep n W0 ([0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> const 0)).
Qed.

(* Les deux autres decalages de queue (135 et 117 pas) : meme debut de plongee, seul le reste du
   ruban a droite change (1 0^6 1^(c+5) 0 1^... pour c = 7 : 1^12 0 1^2 ; c = 2 : 1^3 0 1^6). *)
Theorem fin_niveau_10_c7_g W n R : 4 <= n ->
  retour_g W 7 [1%nat; O] O n R -->+ W <{{A}} [1;0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. unfold retour_g. rewrite (qz_4 7 0 n R Hn). replace (7 + 3 * 0) with 7 by lia.
  cbn [blocks blk lpow]. execute.
Qed.

Theorem fin_niveau_10_c2_g W n R : 4 <= n ->
  retour_g W 2 [1%nat; O] O n R -->+ W <{{A}} [1;0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. unfold retour_g. rewrite (qz_4 2 0 n R Hn). replace (2 + 3 * 0) with 2 by lia.
  cbn [blocks blk lpow]. execute.
Qed.

Theorem fin_niveau_10_c7 W :
  retour W 7 [1%nat; O] O -->+ W <{{A}} [1;0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> const 0.
Proof.
  pose proof (fin_niveau_10_c7_g W 4 (const 0) (le_n 4)) as H.
  rewrite retour_g_const_any in H. replace (4 - 4) with O in H by lia. rewrite zeros_const in H. exact H.
Qed.

Theorem fin_niveau_10_c2 W :
  retour W 2 [1%nat; O] O -->+ W <{{A}} [1;0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> const 0.
Proof.
  pose proof (fin_niveau_10_c2_g W 4 (const 0) (le_n 4)) as H.
  rewrite retour_g_const_any in H. replace (4 - 4) with O in H by lia. rewrite zeros_const in H. exact H.
Qed.

(* Pour les trois decalages, avec contexte droit explicite (4 <= n) : debut de plongee sur le mur W. *)
Corollary fin_niveau_10_tous_g W c (Hc : offset c) n R : 4 <= n ->
  exists r, retour_g W c [1%nat; O] O n R -->+ W <{{A}} [1] *> r.
Proof.
  intros Hn. destruct Hc as [E | [E | E]]; subst c.
  - exists ([0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> [0]^^(n - 4) *> R).
    replace ([1] *> [0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> [0]^^(n - 4) *> R)
      with ([1;0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> [0]^^(n - 4) *> R) by reflexivity.
    apply fin_niveau_10_g, Hn.
  - exists ([0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> [0]^^(n - 4) *> R).
    replace ([1] *> [0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> [0]^^(n - 4) *> R)
      with ([1;0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> [0]^^(n - 4) *> R) by reflexivity.
    apply fin_niveau_10_c7_g, Hn.
  - exists ([0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> [0]^^(n - 4) *> R).
    replace ([1] *> [0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> [0]^^(n - 4) *> R)
      with ([1;0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> [0]^^(n - 4) *> R) by reflexivity.
    apply fin_niveau_10_c2_g, Hn.
Qed.

(* Pour les trois decalages : la liste 1 0 avec T0 mene a un debut de plongee sur le mur W. *)
Corollary fin_niveau_10_tous W c (Hc : offset c) :
  exists r, retour W c [1%nat; O] O -->+ W <{{A}} [1] *> r.
Proof.
  destruct Hc as [E | [E | E]]; subst c.
  - exists ([0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> const 0).
    replace ([1] *> [0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> const 0)
      with ([1;0;0;0;0;0;0] *> [1]^^6 *> [0] *> [1]^^7 *> const 0) by reflexivity.
    apply fin_niveau_10.
  - exists ([0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> const 0).
    replace ([1] *> [0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> const 0)
      with ([1;0;0;0;0;0;0] *> [1]^^12 *> [0] *> [1]^^2 *> const 0) by reflexivity.
    apply fin_niveau_10_c7.
  - exists ([0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> const 0).
    replace ([1] *> [0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> const 0)
      with ([1;0;0;0;0;0;0] *> [1]^^3 *> [0] *> [1]^^6 *> const 0) by reflexivity.
    apply fin_niveau_10_c2.
Qed.
