(* Machine 2 : "1 0" en tete avec X vide (carte F19, cas restant), toute queue j, trois decalages.

   Depuis  retour_g W c [1; 0] j n R  la marque et le prefixe "1 0" fusionnent avec la queue
   (F19.fusion_10_vide) :  W 111 A> 0 1^(7 + c + 3j) 0^n R.  Cette marque suivie de quatre zeros est
   la queue d'un autre decalage (7 + c + 3j = c' + 3j' avec c' dans {7, 2, 6}) : le balayage [tailA]
   laisse la pile  W 111 1 (011)^j' 111  avec la tete en A sur son sommet et 1^(c'+1) a droite. La tete
   mange alors trois 1 ([eat]), puis traverse la pile (011)^j' bloc par bloc (demi-tour [bounce] puis
   deux cases mangees : [pile_bloc], [pile_sweep]) et mange le dernier 1 : debut de plongee sur le mur
   W 111, ruban droit  1 000 1^(3j') 0 1^c'  puis les n - 4 zeros restants et R.
   Verifie au traceur pour q = 5 a 29 (toujours quatre zeros lus), puis prouve ici pour tout j.
   Le cas j = 0 redonne les trois fins de niveau de Plongee.v (fin_niveau_10_*_g), par un autre chemin.

   Le meme fichier traite  1 0 1 0  avec T0 (E1 suivie d'un bloc vide, liste [1; 0; 1; 0]) pour les
   trois decalages par calcul direct ([execute]) : la fusion donne la marque 3 suivie d'un bloc vide
   (0 1^10 0 0 1^c), puis la machine atteint un debut de plongee sur le mur W 111 en lisant quatre zeros.
   La version a j quelconque de ce second cas n'est pas prouvee (voir README). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 Plongee Niveau PM F19.

(* ---------- Traversee de la pile (011)^j par le front de plongee ---------- *)

(* Un bloc 110 de la pile (ecrit [0;1;1] vers la tete) : demi-tour sur le 0 puis deux cases mangees. *)
Lemma pile_bloc l Y : l <* [0;1;1] <{{A}} [1;0;0] *> Y -->* l <{{A}} [1;0;0;1;1;1] *> Y.
Proof. execute. Qed.

Lemma pile_sweep j : forall l Y,
  l <* [0;1;1]^^j <{{A}} [1;0;0] *> Y -->* l <{{A}} [1;0;0] *> [1]^^(3 * j) *> Y.
Proof.
  induction j as [|j IH]; intros l Y.
  - fin.
  - cbn [lpow]. rewrite Str_app_assoc. fol pile_bloc.
    replace ([1;0;0;1;1;1] *> Y) with ([1;0;0] *> [1;1;1] *> Y) by reflexivity.
    fol IH. replace (3 * S j) with (3 * j + 3) by lia. rewrite lpow_add. fin.
Qed.

(* ---------- La marque 1^(c + 3j) suivie de quatre zeros : debut de plongee sur l ---------- *)
Theorem marque_queue c (Hc : offset c) j l r :
  l {{A}}> [0] *> [1]^^(c + 3 * j) *> [0;0;0;0] *> r -->*
  l <{{A}} [1;0;0;0] *> [1]^^(3 * j) *> [0] *> [1]^^c *> r.
Proof.
  fol (tailA c Hc j).
  replace (l <* [1] <* [0;1;1]^^j <* [1;1;1]) with (l <* [1] <* [0;1;1]^^j <* [1]^^2 <* [1]) by reflexivity.
  rewrite (lpow_S c [1]). rewrite Str_app_assoc.
  fol (eat 2).
  replace ([1] *> [0]^^(S 2) *> [1]^^c *> r) with ([1;0;0] *> [0] *> [1]^^c *> r) by reflexivity.
  fol (pile_sweep j).
  replace ([1;0;0] *> [1]^^(3 * j) *> [0] *> [1]^^c *> r)
    with ([1] *> [0;0] *> [1]^^(3 * j) *> [0] *> [1]^^c *> r) by reflexivity.
  fol eat1. fin.
Qed.

(* Decoupage de n >= 4 zeros. *)
Lemma zeros4 n (R : side) : 4 <= n -> [0]^^n *> R = [0;0;0;0] *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. assert (E : n = 4 + (n - 4)) by lia. rewrite E at 1. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.

(* 7 + c + 3j est une queue d'un autre decalage. *)
Lemma sept_offset c (Hc : offset c) j : exists c' j', offset c' /\ 7 + (c + 3 * j) = c' + 3 * j'.
Proof.
  destruct Hc as [E | [E | E]]; subst c.
  - exists 7, (S (S j)). split; [right; left; reflexivity | lia].
  - exists 2, (S (S (S (S j)))). split; [right; right; reflexivity | lia].
  - exists 6, (S j). split; [left; reflexivity | lia].
Qed.

(* ---------- F19, X vide : la liste [1; 0] avec toute queue j mene a un debut de plongee ---------- *)
Theorem fin_niveau_10_j_g W c (Hc : offset c) j n R : 4 <= n ->
  exists r, retour_g W c [1%nat; O] j n R -->+ W <* [1;1;1] <{{A}} [1] *> r.
Proof.
  intros Hn. destruct (sept_offset c Hc j) as [c' [j' [Hc' E]]].
  exists ([0;0;0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R).
  eapply progress_evstep_trans; [apply fusion_10_vide |].
  rewrite E, (zeros4 n R Hn).
  fol (marque_queue c' Hc' j'). fin.
Qed.

(* Forme [plongee_depuis] : debut de plongee sur le mur W 111. *)
Corollary fin_niveau_10_j_plongee W c (Hc : offset c) j n R : 4 <= n ->
  exists K, retour_g W c [1%nat; O] j n R -->+ K /\ plongee_depuis (W <* [1;1;1]) K.
Proof.
  intros Hn. destruct (fin_niveau_10_j_g W c Hc j n R Hn) as [r Hr].
  exists (W <* [1;1;1] <{{A}} [1] *> r). split; [exact Hr | exists r; reflexivity].
Qed.

(* ---------- E1 suivie d'un bloc vide, liste [1; 0; 1; 0] avec T0 : calcul direct ---------- *)
(* La fusion (F19.fusion_10_g avec x = 1) donne  W 111 A> 0 1^10 0 0 1^c 0^n R ; quatre zeros lus. *)
Theorem fin_niveau_1010_c6_g W n R : 4 <= n ->
  retour_g W 6 [1%nat; O; 1%nat; O] O n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0;1;1;1;0] *> [1]^^7 *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. unfold retour_g. rewrite (qz_4 6 0 n R Hn). replace (6 + 3 * 0) with 6 by lia.
  cbn [blocks blk lpow]. execute.
Qed.

Theorem fin_niveau_1010_c7_g W n R : 4 <= n ->
  retour_g W 7 [1%nat; O; 1%nat; O] O n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0] *> [1]^^9 *> [0;1;1] *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. unfold retour_g. rewrite (qz_4 7 0 n R Hn). replace (7 + 3 * 0) with 7 by lia.
  cbn [blocks blk lpow]. execute.
Qed.

Theorem fin_niveau_1010_c2_g W n R : 4 <= n ->
  retour_g W 2 [1%nat; O; 1%nat; O] O n R -->+
  W <* [1;1;1] <{{A}} [1;0;0;0;1;1;1;0;1;1;1;0;0] *> [1]^^6 *> [0]^^(n - 4) *> R.
Proof.
  intros Hn. unfold retour_g. rewrite (qz_4 2 0 n R Hn). replace (2 + 3 * 0) with 2 by lia.
  cbn [blocks blk lpow]. execute.
Qed.

Corollary fin_niveau_1010_tous_g W c (Hc : offset c) n R : 4 <= n ->
  exists r, retour_g W c [1%nat; O; 1%nat; O] O n R -->+ W <* [1;1;1] <{{A}} [1] *> r.
Proof.
  intros Hn. destruct Hc as [E | [E | E]]; subst c.
  - eexists. eapply (fin_niveau_1010_c6_g W n R Hn).
  - eexists. eapply (fin_niveau_1010_c7_g W n R Hn).
  - eexists. eapply (fin_niveau_1010_c2_g W n R Hn).
Qed.

(* ---------- La fermeture de la famille PM, avec la liste des cas restants ----------
   Depuis tout retour au mur dont la liste est dans PM (n >= 4 zeros) : la machine atteint sans
   s'arreter un retour au mur (mur grandi de 3) dont la liste est dans PM, ou un debut de plongee sur le
   mur grandi ; ou bien la liste est l'une des formes "1 0" en tete non encore couvertes :
   1 0 1 Z (E1, Z sans bloc vide en tete : couverte par E1_E2_g quand Z a un passage),
   1 0 1 0 Z1 avec Z1 <> [] ou j <> 0, et 1 0 b Y avec b >= 2 (mecanisme F19, couvert par F19_pm quand Y
   est dans PM sans "1 0" en tete). Les listes [1; 0] (toute queue) et [1; 0; 1; 0] T0 sont closes ici. *)
Definition reste_pm (Ls : list nat) (j : nat) : Prop :=
  (exists Z, Ls = 1%nat :: O :: 1%nat :: Z /\ headok Z)
  \/ (exists Z1, Ls = 1%nat :: O :: 1%nat :: O :: Z1 /\ ~ (Z1 = [] /\ j = O))
  \/ (exists b Y, Ls = 1%nat :: O :: b :: Y /\ 2 <= b).

Theorem fermeture_pm_g2 W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  reste_pm Ls j \/
  exists k K, k <= 4 /\ retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j', K = retour_g (W <* [1;1;1]) c Ls' j' (n - k) R /\ PM Ls' j')
    \/ plongee_depuis (W <* [1;1;1]) K ).
Proof.
  intros HL Hn.
  destruct (fermeture_pm_g W c Hc Ls j n R HL Hn) as [[X EX] | H]; [| right; exact H].
  subst Ls. destruct (tete10_cas X HL) as [[Z [EZ HZ]] | [[Z1 [EZ HZ1]] | [EX | [b [Y [EY Hb]]]]]].
  - left. left. exists Z. subst X. auto.
  - subst X.
    destruct (list_eq_dec Nat.eq_dec Z1 []) as [E1 | E1]; destruct (Nat.eq_dec j O) as [Ej | Ej].
    + subst Z1 j. right. destruct (fin_niveau_1010_tous_g W c Hc n R Hn) as [r Hr].
      exists O, (W <* [1;1;1] <{{A}} [1] *> r). split; [lia |]. split; [exact Hr |].
      right. exists r. reflexivity.
    + left. right. left. exists Z1. split; [reflexivity | intros [_ E]; exact (Ej E)].
    + left. right. left. exists Z1. split; [reflexivity | intros [E _]; exact (E1 E)].
    + left. right. left. exists Z1. split; [reflexivity | intros [E _]; exact (E1 E)].
  - subst X. right. destruct (fin_niveau_10_j_g W c Hc j n R Hn) as [r Hr].
    exists O, (W <* [1;1;1] <{{A}} [1] *> r). split; [lia |]. split; [exact Hr |].
    right. exists r. reflexivity.
  - subst X. left. right. right. exists b, Y. auto.
Qed.
