(* Machine 2 : le reveil d'une liste gelee, marque generalisee du compteur et marque quelconque de la liste gelee
   (carte F22, cas « a marque k » et cas irreguliers), 11 decembre 2026.

   Deux generalisations de ReveilGeneral.reveil_general, lues au banc (bb6/collision/reveils/banc_reveils.py) puis
   prouvees ici pour les huit cas reguliers (c, g) :

   1. Le compteur porte une marque generalisee 1^(3k+1), k = kk + 1 >= 1 (juste apres E1 ou une fusion F19) :
      la marque est absorbee par le mur sous la forme  mur_k kk W  suivi de  0 0  (F19.markerkP), et le reste du
      passage de collision est inchange. La couche laissee est  mur_k kk W | 0 0 | rstack L' | debris | 1 1 : c'est
      une piece MurK suivie d'une couche de reveil ordinaire, deja dans la grammaire GAUCHE de INVARIANT.md.

   2. La liste gelee porte une marque fondue 1^(3m+1), m = mm + 1 >= 1 (m = 2, soit 1^7, est le cas regulier ;
      m = 1, soit 1111, est la liste gelee restante apres l'absorption des cas irreguliers c = 7 trou pair et c = 2
      trou 1 ; m >= 3 vient d'une liste gelee a marque generalisee). Le micro-passage de collision se decompose en
      trois temps : un prelude propre a (c, g) qui ne lit que le trou et la premiere case de la marque ([pre_*]),
      le balayage des 3 mm uns suivants par Regles.rsB (un chiffre 110 par groupe de trois), et une fin commune
      ([fin_reveil] : 110 B> 1 0 1 devient 11 0 0 A> 0 1). Les debris generalises  debris_reveil_m mm  sont les
      debris reguliers ou le dernier  110  (celui qui precede le  11  du mur neuf) est repete mm fois au lieu
      d'une fois :

        (6, 0) : 1 (110)^(j+2) (110)^mm 11            (6, 1) : 1 (110)^(j+2) 1 (110)^mm 11
        (6, 2) : 1 (110)^j 1110 1110 (110)^mm 11      (6, 3) : 1 (110)^j 1110 1110 1 (110)^mm 11
        (7, 1) : 1 (110)^(j+2) 0 1 (110)^mm 11        (7, 3) : 1 (110)^j 1110 1110 0 1 (110)^mm 11
        (2, 2) : 1 (110)^j 1111 (110)^mm 11           (2, 3) : 1 (110)^j 1111 1 (110)^mm 11

      Pour mm = 1 on retrouve exactement debris_reveil (lemme debris_reveil_m_1). Pour mm = 0 (liste gelee a
      marque 1111), le fragment  1 (110)^0 11 = 111  est un chiffre nul gele suivi du mur neuf : la couche reste dans
      la grammaire GAUCHE (chiffre nul compris).

   L'enonce principal [reveil_k_m] combine les deux. Les cas irreguliers eux-memes (c = 7 trou pair : un retour
   d'absorption sur le mur plein ; c = 2 trou 1 : deux ou trois retours d'absorption) ne sont pas prouves en
   general : la seconde phase (le reveil contre la liste gelee restante, a marque 1111, trou 2, decalage 6) est
   couverte par reveil_k_m avec mm = 0, la premiere phase (absorption d'un reliquat par un compteur c = 7 ou c = 2,
   carte F7) reste au banc. Quelques cas complets sont verifies par calcul reflexif a la fin du fichier. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Fond Jonction JonctionMoule PM Niveau F19 DefsK FermetureK PlongeeK FondReel FondReel2 FondReel3 ReveilF9 ReveilGeneral.

(* ---------- 1. Les trois temps du micro-passage ---------- *)

(* La fin commune : la tete en B devant  1 0 1  avec  110  a sa gauche. *)
Lemma fin_reveil l r : l <* [0;1;1] {{B}}> [1;0;1] *> r -->* l <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* Le balayage de la marque gelee 1^(3 (mm+1) + 1) suivi de la fin commune. *)
Lemma balayage_reveil mm l r :
  l {{B}}> [1]^^(3 * S mm + 1) *> [0;1] *> r -->* l <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  replace ([1]^^(3 * S mm + 1) *> [0;1] *> r) with ([1]^^(3 * mm) *> [1;1;1] *> [1;0;1] *> r)
    by (replace (3 * S mm + 1) with (3 * mm + 3 + 1) by lia; rewrite !lpow_add; cbn [lpow]; eqs).
  fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

(* Les preludes : la tete ne lit que le trou et la premiere case de la marque gelee (et, pour g >= 2, les deux derniers
   chiffres 110 du balayage de la queue, qui deviennent 1110). *)
Lemma pre_6_1 l r : l {{B}}> [0] *> [1] *> r -->* l <* [1] {{B}}> [1] *> r.
Proof. execute. Qed.

Lemma pre_6_2 l r : l <* [0;1;1] <* [0;1;1] {{B}}> [0;0] *> [1] *> r -->* l <* [0;1;1;1] <* [0;1;1;1] {{B}}> [1] *> r.
Proof. execute. Qed.

Lemma pre_6_3 l r : l <* [0;1;1] <* [0;1;1] {{B}}> [0;0;0] *> [1] *> r -->* l <* [0;1;1;1] <* [0;1;1;1] <* [1] {{B}}> [1] *> r.
Proof. execute. Qed.

Lemma pre_7_1 l r : l {{B}}> [1;0] *> [1] *> r -->* l <* [0] <* [1] {{B}}> [1] *> r.
Proof. execute. Qed.

Lemma pre_7_3 l r : l <* [0;1;1] <* [0;1;1] {{B}}> [1;0;0;0] *> [1] *> r -->*
  l <* [0;1;1;1] <* [0;1;1;1] <* [0] <* [1] {{B}}> [1] *> r.
Proof. execute. Qed.

Lemma pre_2_2 l r : l {{B}}> [1;1;0;0] *> [1] *> r -->* l <* [1;1;1;1] {{B}}> [1] *> r.
Proof. execute. Qed.

Lemma pre_2_3 l r : l {{B}}> [1;1;0;0;0] *> [1] *> r -->* l <* [1;1;1;1] <* [1] {{B}}> [1] *> r.
Proof. execute. Qed.

(* Le micro-passage complet, par (c, g), pour toute marque gelee 1^(3 (mm+1) + 1). *)
Lemma marque_pre mm r : [1]^^(3 * S mm + 1) *> [0;1] *> r = [1] *> [1]^^(3 * mm) *> [1;1] *> [1;0;1] *> r.
Proof. replace (3 * S mm + 1) with (1 + 3 * mm + 3) by lia. rewrite !lpow_add. cbn [lpow]. eqs. Qed.

Lemma marque_bal mm r : [1] *> [1]^^(3 * mm) *> [1;1] *> [1;0;1] *> r = [1]^^(3 * mm) *> [1;1;1] *> [1;0;1] *> r.
Proof.
  replace ([1]^^(3 * mm) *> [1;1;1] *> [1;0;1] *> r) with ([1]^^(3 * mm + 3) *> [1;0;1] *> r) by (rewrite lpow_add; cbn [lpow]; eqs).
  replace (3 * mm + 3) with (1 + 3 * mm + 2) by lia. rewrite !lpow_add. cbn [lpow]. eqs.
Qed.

Lemma coll_6_0_m mm l r :
  l {{B}}> [1]^^(3 * S mm + 1) *> [0;1] *> r -->* l <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. apply balayage_reveil. Qed.

Lemma coll_6_1_m mm l r :
  l {{B}}> [0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r -->*
  l <* [1] <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite marque_pre. fol pre_6_1. rewrite marque_bal. fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

Lemma coll_6_2_m mm l r :
  l <* [0;1;1] <* [0;1;1] {{B}}> [0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r -->*
  l <* [0;1;1;1] <* [0;1;1;1] <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite marque_pre. fol pre_6_2. rewrite marque_bal. fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

Lemma coll_6_3_m mm l r :
  l <* [0;1;1] <* [0;1;1] {{B}}> [0;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r -->*
  l <* [0;1;1;1] <* [0;1;1;1] <* [1] <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite marque_pre. fol pre_6_3. rewrite marque_bal. fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

Lemma coll_7_1_m mm l r :
  l {{B}}> [1;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r -->*
  l <* [0] <* [1] <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite marque_pre. fol pre_7_1. rewrite marque_bal. fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

Lemma coll_7_3_m mm l r :
  l <* [0;1;1] <* [0;1;1] {{B}}> [1;0;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r -->*
  l <* [0;1;1;1] <* [0;1;1;1] <* [0] <* [1] <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite marque_pre. fol pre_7_3. rewrite marque_bal. fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

Lemma coll_2_2_m mm l r :
  l {{B}}> [1;1;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r -->*
  l <* [1;1;1;1] <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite marque_pre. fol pre_2_2. rewrite marque_bal. fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

Lemma coll_2_3_m mm l r :
  l {{B}}> [1;1;0;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r -->*
  l <* [1;1;1;1] <* [1] <* [0;1;1]^^mm <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof.
  rewrite marque_pre. fol pre_2_3. rewrite marque_bal. fol (rsB mm). fol rsB3. apply fin_reveil.
Qed.

(* ---------- 2. Les debris generalises et le mur neuf ---------- *)

Definition debris_reveil_m (mm j c g : nat) (l : side) : side :=
  match c, g with
  | 6%nat, 0%nat => l <* [0;1;1]^^(j + 2) <* [0;1;1]^^mm <* [1;1]
  | 6%nat, 1%nat => l <* [0;1;1]^^(j + 2) <* [1] <* [0;1;1]^^mm <* [1;1]
  | 6%nat, 2%nat => l <* [0;1;1]^^j <* [0;1;1;1] <* [0;1;1;1] <* [0;1;1]^^mm <* [1;1]
  | 6%nat, 3%nat => l <* [0;1;1]^^j <* [0;1;1;1] <* [0;1;1;1] <* [1] <* [0;1;1]^^mm <* [1;1]
  | 7%nat, 1%nat => l <* [0;1;1]^^(j + 2) <* [0] <* [1] <* [0;1;1]^^mm <* [1;1]
  | 7%nat, 3%nat => l <* [0;1;1]^^j <* [0;1;1;1] <* [0;1;1;1] <* [0] <* [1] <* [0;1;1]^^mm <* [1;1]
  | 2%nat, 2%nat => l <* [0;1;1]^^j <* [1;1;1;1] <* [0;1;1]^^mm <* [1;1]
  | 2%nat, 3%nat => l <* [0;1;1]^^j <* [1;1;1;1] <* [1] <* [0;1;1]^^mm <* [1;1]
  | _, _ => l
  end.

Definition mur_reveil_m (mm : nat) (B : side) (L : list nat) (j c g : nat) : side :=
  debris_reveil_m mm j c g (rstack L B <* [1]).

(* mm = 1 (marque gelee 1^7) : ce sont les debris reguliers. *)
Lemma debris_reveil_m_1 j c g l : regulier c g -> debris_reveil_m 1 j c g l = debris_reveil j c g l.
Proof.
  intros [[Ec Hg] | [[Ec Hg] | [Ec Hg]]]; subst c; unfold debris_reveil_m, debris_reveil.
  - destruct g as [|[|[|[|g]]]]; [| | | | lia]; cbn [lpow]; eqs.
  - destruct Hg as [Eg | Eg]; subst g; cbn [lpow]; eqs.
  - destruct Hg as [Eg | Eg]; subst g; cbn [lpow]; eqs.
Qed.

Lemma mur_reveil_m_1 B L j c g : regulier c g -> mur_reveil_m 1 B L j c g = mur_reveil B L j c g.
Proof. intros Hr. unfold mur_reveil_m, mur_reveil. apply debris_reveil_m_1, Hr. Qed.

Lemma mur_reveil_m_app mm B P L j c g : mur_reveil_m mm (rstack P B) L j c g = mur_reveil_m mm B (P ++ L) j c g.
Proof. unfold mur_reveil_m. rewrite rstack_app. reflexivity. Qed.

(* Lectures comme listes gelees (mm quelconque) : les debris sont des chiffres geles, chiffre nul compris. *)
(* (6, 0) et (6, 2) : la lecture rstack demande de regrouper  (110)^(j+2) (110)^mm  en un seul chiffre (ou (110)^mm en
   S mm) ; ces deux egalites de piles ne sont pas ecrites ici (commutation de deux puissances de [0;1;1]). *)
Lemma mur_reveil_m_6_1 mm B L j : mur_reveil_m mm B L j 6 1 = rstack (L ++ [j + 2; mm]) B <* [1;1].
Proof. unfold mur_reveil_m, debris_reveil_m. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_m_6_3 mm B L j : mur_reveil_m mm B L j 6 3 = rstack (L ++ [j; 1%nat; 1%nat; mm]) B <* [1;1].
Proof. unfold mur_reveil_m, debris_reveil_m. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_m_7_1 mm B L j : mur_reveil_m mm B L j 7 1 = rstack [mm] (rstack (L ++ [j + 2]) B <* [0]) <* [1;1].
Proof. unfold mur_reveil_m, debris_reveil_m. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_m_7_3 mm B L j : mur_reveil_m mm B L j 7 3 = rstack [mm] (rstack (L ++ [j; 1%nat; 1%nat]) B <* [0]) <* [1;1].
Proof. unfold mur_reveil_m, debris_reveil_m. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_m_2_2 mm B L j : mur_reveil_m mm B L j 2 2 = rstack (L ++ [j]) B <* [1;1;1;1] <* [0;1;1]^^mm <* [1;1].
Proof. unfold mur_reveil_m, debris_reveil_m. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_m_2_3 mm B L j : mur_reveil_m mm B L j 2 3 = rstack (L ++ [j]) B <* [1;1;1;1] <* [1] <* [0;1;1]^^mm <* [1;1].
Proof. unfold mur_reveil_m, debris_reveil_m. rewrite rstack_app. reflexivity. Qed.

(* ---------- 3. Le passage de collision, marque gelee quelconque ---------- *)

Lemma split71 j X : [1]^^(S (6 + 3 * j)) *> X = [1]^^(3 * (j + 2)) *> [1] *> X.
Proof. replace (S (6 + 3 * j)) with (3 * (j + 2) + 1) by lia. rewrite lpow_add. eqs. Qed.

Lemma split21 j X : [1]^^(S (1 + 3 * j)) *> X = [1]^^(3 * j) *> [1;1] *> X.
Proof. replace (S (1 + 3 * j)) with (3 * j + 2) by lia. rewrite lpow_add. eqs. Qed.

Lemma core_coll_A_m mm B c g (Hr : regulier c g) L (HL : nz L) j F' F1 cF (HcF : offset cF) n n' r :
  headok F' ->
  (forall V, V <* [0] {{A}}> blocks F' *> qz cF 0 n r -->* V <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r) ->
  B {{A}}> blocks L *> qz c j g ([1]^^(3 * S mm + 1) *> blocks F' *> qz cF 0 n r) -->*
  mur_reveil_m mm B L j c g <* [0] <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r.
Proof.
  intros HF Hcore.
  destruct (offset_pos cF HcF) as [cF' EcF].
  assert (Hsh : exists r', blocks F' *> qz cF 0 n r = [0;1] *> r').
  { rewrite qz_eq. replace (cF + 3 * 0) with (S cF') by lia. apply shape, HF. }
  destruct Hsh as [r' Er'].
  destruct Hr as [[Ec Hg] | [[Ec Hg] | [Ec Hg]]]; subst c.
  - rewrite qz_eq. replace (6 + 3 * j) with (S (5 + 3 * j)) by lia.
    fol (rsList L HL). replace (S (5 + 3 * j)) with (3 * (j + 2)) by lia.
    fol startA. fol rsB. rewrite Er'.
    destruct g as [|[|[|[|g]]]]; [| | | | lia].
    + replace ([0]^^0 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      fol (coll_6_0_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 6 0 <* [0])).
    + replace ([0]^^1 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      fol (coll_6_1_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 6 1 <* [0])).
    + replace ([0]^^2 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      replace (j + 2) with (S (S j)) by lia.
      replace (rstack L B <* [1] <* [0;1;1]^^(S (S j))) with (rstack L B <* [1] <* [0;1;1]^^j <* [0;1;1] <* [0;1;1]) by eqs.
      fol (coll_6_2_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 6 2 <* [0])).
    + replace ([0]^^3 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([0;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      replace (j + 2) with (S (S j)) by lia.
      replace (rstack L B <* [1] <* [0;1;1]^^(S (S j))) with (rstack L B <* [1] <* [0;1;1]^^j <* [0;1;1] <* [0;1;1]) by eqs.
      fol (coll_6_3_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 6 3 <* [0])).
  - rewrite qz_eq. replace (7 + 3 * j) with (S (6 + 3 * j)) by lia.
    fol (rsList L HL). fol startA.
    rewrite split71.
    fol rsB. rewrite Er'.
    destruct Hg as [Eg | Eg]; subst g.
    + replace ([1] *> [0]^^1 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([1;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      fol (coll_7_1_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 7 1 <* [0])).
    + replace ([1] *> [0]^^3 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([1;0;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      replace (j + 2) with (S (S j)) by lia.
      replace (rstack L B <* [1] <* [0;1;1]^^(S (S j))) with (rstack L B <* [1] <* [0;1;1]^^j <* [0;1;1] <* [0;1;1]) by eqs.
      fol (coll_7_3_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 7 3 <* [0])).
  - rewrite qz_eq. replace (2 + 3 * j) with (S (1 + 3 * j)) by lia.
    fol (rsList L HL). fol startA.
    rewrite split21.
    fol rsB. rewrite Er'.
    destruct Hg as [Eg | Eg]; subst g.
    + replace ([1;1] *> [0]^^2 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([1;1;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      fol (coll_2_2_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 2 2 <* [0])).
    + replace ([1;1] *> [0]^^3 *> [1]^^(3 * S mm + 1) *> [0;1] *> r') with ([1;1;0;0;0] *> [1]^^(3 * S mm + 1) *> [0;1] *> r') by reflexivity.
      fol (coll_2_3_m mm). rewrite <- Er'. exact (Hcore (mur_reveil_m mm B L j 2 3 <* [0])).
Qed.

Lemma core_coll_m mm c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n n' r :
  headok F' ->
  (forall V, V <* [0] {{A}}> blocks F' *> qz cF 0 n r -->* V <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r) ->
  forall B, B {{A}}> blocks L *> qz c j g ([1]^^(3 * S mm + 1) *> blocks F' *> qz cF 0 n r) -->*
  mur_reveil_m mm B L' j' c g <* [0] <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r.
Proof.
  intros HF Hcore. induction Hc as [L j HL | P m X j L' j' HP Hc IH]; intros B.
  - apply core_coll_A_m; assumption.
  - rewrite blocks_app_r, blocks_cons.
    destruct (bump_shape_g c X j g ([1]^^(3 * S mm + 1) *> blocks F' *> qz cF 0 n r)) as [R' [E1 E2]]. rewrite E1.
    replace (3 * S (S m)) with (S (3 * m + 5)) by lia.
    fol (rsList P HP). replace (S (3 * m + 5)) with (3 * S (S m)) by lia.
    fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
    replace (rstack P B <* [1] <* [0; 1; 1] ^^ m <* [0; 1; 1] <* [1])
      with (rstack P B <* [1] <* [0; 1; 1] ^^ m <* [1;1] <* [0] <* [1]) by reflexivity.
    replace ([1;1;1;1] *> R') with ([1;1] *> [1;1] *> R') by reflexivity.
    fol turn0.
    replace ([0;1] *> [1;1] *> R') with ([0;1;1;1] *> R') by reflexivity. rewrite E2.
    replace (rstack P B <* [1] <* [0; 1; 1] ^^ m <* [1; 1] <* [0; 1])
      with (rstack (P ++ [m; 1%nat]) B) by (rewrite rstack_app; reflexivity).
    fol (IH (rstack (P ++ [m; 1%nat]) B)).
    rewrite mur_reveil_m_app, <- app_assoc. cbn [app]. apply evstep_refl'. reflexivity.
Qed.

(* ---------- 4. L'enonce principal : marque k du compteur, marque m de la liste gelee ---------- *)

(* Le passage complet depuis  retour_k W (S kk) : la marque 1^(3 (kk+1) + 1) devient  mur_k kk W  puis  0 0. *)
Theorem coll_passage_k_m W kk mm c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n n' r :
  headok F' ->
  (forall V, V <* [0] {{A}}> blocks F' *> qz cF 0 n r -->* V <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r) ->
  retour_k W (S kk) c L j g ([1]^^(3 * S mm + 1) *> blocks F' *> qz cF 0 n r) -->+
  retour_g (mur_reveil_m mm (mur_k kk W <* [0;0]) L' j' c g) cF F1 0 n' r.
Proof.
  intros HF Hcore.
  destruct (offset_pos c (regulier_offset c g Hr)) as [c' Ec].
  unfold retour_k. rewrite (qz_eq c j g).
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape L (c' + 3 * j) ([0]^^g *> [1]^^(3 * S mm + 1) *> blocks F' *> qz cF 0 n r) (coll_headok _ _ _ _ Hc)) as [r' E].
  rewrite E. eapply progress_evstep_trans; [apply markerkP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. rewrite <- (qz_eq c j g).
  rewrite mur_k_eq.
  replace (mur_k kk W <* [0] <* [0]) with (mur_k kk W <* [0;0]) by reflexivity.
  fol (core_coll_m mm c g Hr L j L' j' Hc F' F1 cF HcF n n' r HF Hcore). unfold retour_g. apply evstep_refl'. reflexivity.
Qed.

Theorem reveil_k_m W kk mm c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> 4 <= n ->
  exists z, z <= 4 /\
  retour_k W (S kk) c L j g ([1]^^(3 * S mm + 1) *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
  retour_g (mur_reveil_m mm (mur_k kk W <* [0;0]) L' j' c g) cF F1 0 (n - z) r.
Proof.
  intros Hp Hn. destruct (core_g cF HcF F' 0 F1 0 Hp n r Hn) as [z [Hz Hcore]].
  exists z. split; [exact Hz |].
  replace ([1]^^(3 * S mm + 1) *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r)
    with ([1]^^(3 * S mm + 1) *> blocks F' *> qz cF 0 n r)
    by (rewrite qz_eq; replace (cF + 3 * 0) with cF by lia; reflexivity).
  apply coll_passage_k_m; [exact Hr | exact Hc | exact HcF | eapply pas_headok; exact Hp | exact Hcore].
Qed.

(* ---------- 5. Corollaires : les deux generalisations separement, et le cas regulier retrouve ---------- *)

(* Marque k du compteur, liste gelee ordinaire (1^7) : la couche est  mur_k kk W | 0 0 | couche de reveil ordinaire. *)
Corollary reveil_k W kk c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> 4 <= n ->
  exists z, z <= 4 /\
  retour_k W (S kk) c L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
  retour_g (mur_reveil (mur_k kk W <* [0;0]) L' j' c g) cF F1 0 (n - z) r.
Proof.
  intros Hp Hn. destruct (reveil_k_m W kk 1 c g Hr L j L' j' Hc F' F1 cF HcF n r Hp Hn) as [z [Hz H]].
  exists z. split; [exact Hz |]. rewrite (mur_reveil_m_1 _ _ _ _ _ Hr) in H. exact H.
Qed.

(* Marque 1 du compteur, liste gelee a marque 1^(3 (mm+1) + 1) : en particulier mm = 0 (liste gelee a marque 1111,
   la seconde phase des cas irreguliers). *)
Corollary reveil_m W mm c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> 4 <= n ->
  exists z, z <= 4 /\
  retour_g W c L j g ([1]^^(3 * S mm + 1) *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
  retour_g (mur_reveil_m mm (W <* [1;1;1] <* [0;0]) L' j' c g) cF F1 0 (n - z) r.
Proof.
  intros Hp Hn. destruct (reveil_k_m W 0 mm c g Hr L j L' j' Hc F' F1 cF HcF n r Hp Hn) as [z [Hz H]].
  exists z. split; [exact Hz |]. rewrite <- retour_k_1. exact H.
Qed.

Corollary reveil_1111 W c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> 4 <= n ->
  exists z, z <= 4 /\
  retour_g W c L j g ([1;1;1;1] *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
  retour_g (mur_reveil_m 0 (W <* [1;1;1] <* [0;0]) L' j' c g) cF F1 0 (n - z) r.
Proof. intros Hp Hn. exact (reveil_m W 0 c g Hr L j L' j' Hc F' F1 cF HcF n r Hp Hn). Qed.

(* Le cas regulier de ReveilGeneral est retrouve (kk = 0, mm = 1), au type pres. *)
Lemma reveil_general_retrouve W c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> 4 <= n ->
  exists z, z <= 4 /\
  retour_g W c L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
  retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' c g) cF F1 0 (n - z) r.
Proof.
  intros Hp Hn. destruct (reveil_k W 0 c g Hr L j L' j' Hc F' F1 cF HcF n r Hp Hn) as [z [Hz H]].
  exists z. split; [exact Hz |]. rewrite <- retour_k_1. exact H.
Qed.

(* La couche a marque k est dans la grammaire des murs : mur_k kk W est une piece MurK (FermetureK), la suite est la
   couche ordinaire. Le mur neuf a marque gelee quelconque est encore une liste gelee rstack suivie de 11 pour c = 6,
   trou 1 ou 3 (lemmes mur_reveil_m_6_1, mur_reveil_m_6_3), comme au cas regulier ; la jonction du fond
   (ReveilGeneral, section 7) s'y applique mot pour mot avec la liste lue dans ces lemmes.

   Les cas irreguliers complets (absorption puis reveil) ne sont pas prouves ici : leur premiere phase est une
   collision avec un reliquat (carte F7, c = 7 et c = 2), au banc seulement ; leur seconde phase est reveil_1111. *)
