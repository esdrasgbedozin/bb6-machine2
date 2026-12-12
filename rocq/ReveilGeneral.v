(* Machine 2 : le reveil d'une liste gelee, enonce general (carte F22), 10 decembre 2026.

   Ce fichier demontre pour toute liste L (sans bloc vide, ou dont le passage est une regle B emboitee qui finit par
   une regle A : relation [coll]), toute queue j, toute liste gelee F' qui a un passage `pas F' 0 F1 0`, tout decalage
   gele cF, tout mur W et tout contexte droit  0^n r  (4 <= n), le passage de collision que ReveilF9.v ne prouvait
   que pour douze cas concrets :

     retour_g W c L j g (1^7 blocks F' 0 1^cF 0^n r)  -->+  retour_g (mur_reveil (W 111 0 0) L' j' c g) cF F1 0 (n - k) r

   pour les cas reguliers  (c, g)  :  c = 6 et g <= 3 ;  c = 7 et g = 1 ou 3 ;  c = 2 et g = 2 ou 3   ([regulier]).
   Le mur neuf  mur_reveil B L' j' c g  est  rstack L' B  puis  1 (110)^(j'+2)  (ou (110)^j' pour c = 2) puis des debris
   qui ne dependent que de (c, g), puis les deux uns du mur neuf (definition [mur_reveil], tableau ci-dessous).

   Mecanisme, en trois lemmes de la bibliotheque et un lemme nouveau par (c, g) :
   1. le compteur R fait son passage ordinaire jusqu'au balayage de la queue (Regles.rsList, startA, rsB) : la tete
      est en B juste apres  (011)^(j+2)  (c = 6), devant  1  (c = 7) ou  1 1  (c = 2), avec a droite  0^g 1^7 0 1 ... ;
   2. le micro-passage de collision ([coll_6_0] a [coll_2_3], calcul direct `execute`, 11 a 39 pas) : la tete ne lit
      que  0^g 1^7  et le  0 1  qui ouvre la liste gelee (jamais W, au plus deux blocs 011 a gauche), et arrive en A
      sur ce 0 avec, a gauche,  mur_reveil ... 0  : c'est  V 0 A> blocks F' ...  avec  V = mur_reveil ... 0 ;
   3. le coeur Regles.core_g (toute derivation de `pas` est realisee par la machine, pour tout contexte gauche V)
      execute le passage  pas F' 0 F1 0  de la liste gelee et rend  V <A 1111 blocks F1 ... , c'est-a-dire le retour
      retour_g (mur_reveil ...) cF F1 0 ... : la liste gelee est reveillee, R est enfoui sous le mur neuf.
   Pour une regle B de R (bloc vide dans L), le demi-tour de Regles.coreB (rsEnd, turn0) gele  P  et  m 1  sous la
   forme  rstack (P ++ [m; 1])  et la collision a lieu dans le sous-passage ([coll_B]).

   Formes de  mur_reveil B L j c g  (lu de B vers la tete ; lemmes mur_reveil_6_0 ... mur_reveil_2_3) :
     (6, 0) : rstack L B | 1 (110)^(j+2) | 110 | 11                 = rstack (L ++ [j+3]) B 11
     (6, 1) : rstack L B | 1 (110)^(j+2) | 1110 | 11                = rstack (L ++ [j+2; 1]) B 11
     (6, 2) : rstack L B | 1 (110)^j | 1110 1110 110 | 11           = rstack (L ++ [j; 1; 2]) B 11
     (6, 3) : rstack L B | 1 (110)^j | 1110 1110 1110 | 11          = rstack (L ++ [j; 1; 1; 1]) B 11
     (7, 1) : rstack L B | 1 (110)^(j+2) | 0 1110 | 11              = rstack [1] (rstack (L ++ [j+2]) B 0) 11   (0 0 interieur)
     (7, 3) : rstack L B | 1 (110)^j | 1110 1110 0 1110 | 11        = rstack [1] (rstack (L ++ [j; 1; 1]) B 0) 11
     (2, 2) : rstack L B | 1 (110)^j | 1^6 0 | 11                   = rstack (L ++ [j]) B 1^6 0 11   (le reliquat de FondReel3)
     (2, 3) : rstack L B | 1 (110)^j | 1^7 0 | 11                   = rstack (L ++ [j]) B 1^7 0 11
   Pour j = 0 et c = 6, g = 2 ou 3, le fragment  1 1110  est a la fois rstack [0; 1] et DefsK.mur_pont 0 (mur_pont_0_rstack) :
   c'est la lecture de ReveilF9.mur_neuf_c6_g2_L21. Ces lectures servent au fond (section 7).
   Les douze cas de ReveilF9.v sont retrouves comme corollaires (section 4), au nombre de zeros pres : l'enonce
   general demande  4 <= n  (hypothese de Regles.core_g) la ou le calcul direct voyait que la regle C1 ne lit aucun zero.

   Cas non reguliers : c = 2 et g = 0 est une absorption pure (egalite de rubans, [absorption_c2_g0] : la queue et le
   1^7 forment le chiffre j + 3, la liste gelee devient la suite de la liste de R). Les cas c = 7 avec g pair et c = 2
   avec g = 1 (absorption d'abord, la liste gelee est modifiee, reveil plus tard avec une marque 1111) ne sont pas
   traites ici (voir ARRET_F9.md, 2c). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Fond PM Niveau DefsK FermetureK PlongeeK JonctionMoule FondReel FondReel2 FondReel3 ReveilF9.

(* ---------- 1. Le micro-passage de collision, par (c, g) ---------- *)

(* Dans chaque lemme, l'etat de depart est la tete en B apres le balayage droit de la queue (Regles.rsB), et l'etat
   d'arrivee est  V 0 A> 0 1 ...  avec V 0 = (mur neuf) 0 0 : la tete ne lit ni l, ni au-dela du premier 1 gele. *)

(* c = 6, g = 0 : 1^7 devient 110 110 0. *)
Lemma coll_6_0 l r :
  l {{B}}> [1]^^7 *> [0;1] *> r -->* l <* [0;1;1] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* c = 6, g = 1 : 0 1^7 devient 1110 110 0. *)
Lemma coll_6_1 l r :
  l {{B}}> [0] *> [1]^^7 *> [0;1] *> r -->* l <* [0;1;1;1] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* c = 6, g = 2 : la tete remonte dans les deux derniers blocs 110 ; 110 110 00 1^7 devient 1110 1110 110 110 0. *)
Lemma coll_6_2 l r :
  l <* [0;1;1] <* [0;1;1] {{B}}> [0;0] *> [1]^^7 *> [0;1] *> r -->*
  l <* [0;1;1;1] <* [0;1;1;1] <* [0;1;1] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* c = 6, g = 3 : 110 110 000 1^7 devient 1110 1110 1110 110 0. *)
Lemma coll_6_3 l r :
  l <* [0;1;1] <* [0;1;1] {{B}}> [0;0;0] *> [1]^^7 *> [0;1] *> r -->*
  l <* [0;1;1;1] <* [0;1;1;1] <* [0;1;1;1] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* c = 7, g = 1 : 1 0 1^7 devient 0 1110 110 0. *)
Lemma coll_7_1 l r :
  l {{B}}> [1;0] *> [1]^^7 *> [0;1] *> r -->* l <* [0] <* [0;1;1;1] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* c = 7, g = 3 : 110 110 1 000 1^7 devient 1110 1110 0 1110 110 0. *)
Lemma coll_7_3 l r :
  l <* [0;1;1] <* [0;1;1] {{B}}> [1;0;0;0] *> [1]^^7 *> [0;1] *> r -->*
  l <* [0;1;1;1] <* [0;1;1;1] <* [0] <* [0;1;1;1] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* c = 2, g = 2 : 11 00 1^7 devient 1^6 0 11 0 0 (le reliquat 1^6 0 de FondReel3). *)
Lemma coll_2_2 l r :
  l {{B}}> [1;1;0;0] *> [1]^^7 *> [0;1] *> r -->* l <* [1]^^6 <* [0] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* c = 2, g = 3 : 11 000 1^7 devient 1^7 0 11 0 0. *)
Lemma coll_2_3 l r :
  l {{B}}> [1;1;0;0;0] *> [1]^^7 *> [0;1] *> r -->* l <* [1]^^7 <* [0] <* [1;1] <* [0] <* [0] {{A}}> [0;1] *> r.
Proof. execute. Qed.

(* ---------- 2. Les cas reguliers, le mur neuf, la relation de collision ---------- *)

Definition regulier (c g : nat) : Prop :=
  (c = 6 /\ g <= 3)%nat \/ (c = 7 /\ (g = 1 \/ g = 3))%nat \/ (c = 2 /\ (g = 2 \/ g = 3))%nat.

Lemma regulier_offset c g : regulier c g -> offset c.
Proof. intros [[E _] | [[E _] | [E _]]]; subst; [left | right; left | right; right]; reflexivity. Qed.

(* Les debris propres a (c, g), poses sur  rstack L B 1  (la pile balayee de L et le 1 de depart du balayage de la
   queue), puis les deux uns du mur neuf. *)
Definition debris_reveil (j c g : nat) (l : side) : side :=
  match c, g with
  | 6%nat, 0%nat => l <* [0;1;1]^^(j + 2) <* [0;1;1] <* [1;1]
  | 6%nat, 1%nat => l <* [0;1;1]^^(j + 2) <* [0;1;1;1] <* [1;1]
  | 6%nat, 2%nat => l <* [0;1;1]^^j <* [0;1;1;1] <* [0;1;1;1] <* [0;1;1] <* [1;1]
  | 6%nat, 3%nat => l <* [0;1;1]^^j <* [0;1;1;1] <* [0;1;1;1] <* [0;1;1;1] <* [1;1]
  | 7%nat, 1%nat => l <* [0;1;1]^^(j + 2) <* [0] <* [0;1;1;1] <* [1;1]
  | 7%nat, 3%nat => l <* [0;1;1]^^j <* [0;1;1;1] <* [0;1;1;1] <* [0] <* [0;1;1;1] <* [1;1]
  | 2%nat, 2%nat => l <* [0;1;1]^^j <* [1]^^6 <* [0] <* [1;1]
  | 2%nat, 3%nat => l <* [0;1;1]^^j <* [1]^^7 <* [0] <* [1;1]
  | _, _ => l
  end.

(* Le mur neuf : B = W 111 0 0 (l'ancien mur grandi de 3, le 0 0 du fond), la liste L gelee, les debris. *)
Definition mur_reveil (B : side) (L : list nat) (j c g : nat) : side :=
  debris_reveil j c g (rstack L B <* [1]).

Lemma mur_reveil_app B P L j c g : mur_reveil (rstack P B) L j c g = mur_reveil B (P ++ L) j c g.
Proof. unfold mur_reveil. rewrite rstack_app. reflexivity. Qed.

(* Lectures du mur neuf comme listes gelees (rstack) : les debris sont des chiffres geles, sauf le 0 interieur de c = 7
   et le reliquat 1^6 0 (ou 1^7 0) de c = 2. Le fragment  1 1110  (c = 6, g = 2, j = 0) est a la fois rstack [0; 1] et
   DefsK.mur_pont 0 (lemme mur_pont_0_rstack). *)
Lemma mur_reveil_6_0 B L j : mur_reveil B L j 6 0 = rstack (L ++ [j + 3]) B <* [1;1].
Proof.
  unfold mur_reveil, debris_reveil. rewrite rstack_app. cbn [rstack].
  replace (j + 3) with (S (j + 2)) by lia. cbn [lpow]. repeat rewrite Str_app_assoc. reflexivity.
Qed.

Lemma mur_reveil_6_1 B L j : mur_reveil B L j 6 1 = rstack (L ++ [j + 2; 1%nat]) B <* [1;1].
Proof. unfold mur_reveil, debris_reveil. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_6_2 B L j : mur_reveil B L j 6 2 = rstack (L ++ [j; 1%nat; 2]) B <* [1;1].
Proof. unfold mur_reveil, debris_reveil. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_6_3 B L j : mur_reveil B L j 6 3 = rstack (L ++ [j; 1%nat; 1%nat; 1%nat]) B <* [1;1].
Proof. unfold mur_reveil, debris_reveil. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_7_1 B L j : mur_reveil B L j 7 1 = rstack [1%nat] (rstack (L ++ [j + 2]) B <* [0]) <* [1;1].
Proof. unfold mur_reveil, debris_reveil. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_7_3 B L j : mur_reveil B L j 7 3 = rstack [1%nat] (rstack (L ++ [j; 1%nat; 1%nat]) B <* [0]) <* [1;1].
Proof. unfold mur_reveil, debris_reveil. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_2_2 B L j : mur_reveil B L j 2 2 = rstack (L ++ [j]) B <* [1]^^6 <* [0] <* [1;1].
Proof. unfold mur_reveil, debris_reveil. rewrite rstack_app. reflexivity. Qed.

Lemma mur_reveil_2_3 B L j : mur_reveil B L j 2 3 = rstack (L ++ [j]) B <* [1]^^7 <* [0] <* [1;1].
Proof. unfold mur_reveil, debris_reveil. rewrite rstack_app. reflexivity. Qed.

(* Le fragment gele  0, 1  (1 1110) est la piece mur_pont 0 de la grammaire des murs. *)
Lemma mur_pont_0_rstack l : rstack [O; 1%nat] l = mur_pont 0 l.
Proof. reflexivity. Qed.

(* La relation de collision : le passage de R est une regle A (liste sans bloc vide), ou une regle B dont le
   sous-passage est lui-meme une collision. coll L j L' j' : L' est la liste gelee sous le mur neuf, j' la queue au
   moment de la collision. *)
Inductive coll : list nat -> nat -> list nat -> nat -> Prop :=
| coll_A : forall Ls j, nz Ls -> coll Ls j Ls j
| coll_B : forall P m X j L' j', nz P -> coll (fst (bump X j)) (snd (bump X j)) L' j' ->
    coll (P ++ S (S m) :: O :: X) j (P ++ m :: 1%nat :: L') j'.

Lemma coll_headok L j L' j' : coll L j L' j' -> headok L.
Proof. intros H. destruct H; [apply nz_headok; assumption | apply nz_app_headok; [assumption | lia]]. Qed.

Lemma qz_eq c j n R : qz c j n R = [0] *> [1]^^(c + 3 * j) *> [0]^^n *> R.
Proof. reflexivity. Qed.

(* ---------- 3. Le passage de collision ---------- *)

(* Regle A de R (L sans bloc vide) : balayage de L, de la queue, micro-passage de collision, puis le passage de la
   liste gelee donne par l'hypothese Hcore (Regles.core_g, ou un calcul exact). *)
Lemma core_coll_A B c g (Hr : regulier c g) L (HL : nz L) j F' F1 cF (HcF : offset cF) n n' r :
  headok F' ->
  (forall V, V <* [0] {{A}}> blocks F' *> qz cF 0 n r -->* V <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r) ->
  B {{A}}> blocks L *> qz c j g ([1]^^7 *> blocks F' *> qz cF 0 n r) -->*
  mur_reveil B L j c g <* [0] <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r.
Proof.
  intros HF Hcore.
  destruct (offset_pos cF HcF) as [cF' EcF].
  assert (Hsh : exists r', blocks F' *> qz cF 0 n r = [0;1] *> r').
  { rewrite qz_eq. replace (cF + 3 * 0) with (S cF') by lia. apply shape, HF. }
  destruct Hsh as [r' Er'].
  destruct Hr as [[Ec Hg] | [[Ec Hg] | [Ec Hg]]]; subst c.
  - (* c = 6 : la queue 1^(6 + 3j) est balayee en (011)^(j+2) *)
    rewrite qz_eq. replace (6 + 3 * j) with (S (5 + 3 * j)) by lia.
    fol (rsList L HL). replace (S (5 + 3 * j)) with (3 * (j + 2)) by lia.
    fol startA. fol rsB. rewrite Er'.
    destruct g as [|[|[|[|g]]]]; [| | | | lia].
    + replace ([0]^^0 *> [1]^^7 *> [0;1] *> r') with ([1]^^7 *> [0;1] *> r') by reflexivity.
      fol coll_6_0. rewrite <- Er'. exact (Hcore (mur_reveil B L j 6 0 <* [0])).
    + replace ([0]^^1 *> [1]^^7 *> [0;1] *> r') with ([0] *> [1]^^7 *> [0;1] *> r') by reflexivity.
      fol coll_6_1. rewrite <- Er'. exact (Hcore (mur_reveil B L j 6 1 <* [0])).
    + replace ([0]^^2 *> [1]^^7 *> [0;1] *> r') with ([0;0] *> [1]^^7 *> [0;1] *> r') by reflexivity.
      replace (j + 2) with (S (S j)) by lia.
      replace (rstack L B <* [1] <* [0;1;1]^^(S (S j))) with (rstack L B <* [1] <* [0;1;1]^^j <* [0;1;1] <* [0;1;1]) by eqs.
      fol coll_6_2. rewrite <- Er'. exact (Hcore (mur_reveil B L j 6 2 <* [0])).
    + replace ([0]^^3 *> [1]^^7 *> [0;1] *> r') with ([0;0;0] *> [1]^^7 *> [0;1] *> r') by reflexivity.
      replace (j + 2) with (S (S j)) by lia.
      replace (rstack L B <* [1] <* [0;1;1]^^(S (S j))) with (rstack L B <* [1] <* [0;1;1]^^j <* [0;1;1] <* [0;1;1]) by eqs.
      fol coll_6_3. rewrite <- Er'. exact (Hcore (mur_reveil B L j 6 3 <* [0])).
  - (* c = 7 : (011)^(j+2) puis un 1 isole *)
    rewrite qz_eq. replace (7 + 3 * j) with (S (6 + 3 * j)) by lia.
    fol (rsList L HL). fol startA.
    replace ([1]^^(S (6 + 3 * j)) *> [0]^^g *> [1]^^7 *> blocks F' *> qz cF 0 n r)
      with ([1]^^(3 * (j + 2)) *> [1] *> [0]^^g *> [1]^^7 *> blocks F' *> qz cF 0 n r)
      by (replace (S (6 + 3 * j)) with (3 * (j + 2) + 1) by lia; rewrite lpow_add; eqs).
    fol rsB. rewrite Er'.
    destruct Hg as [Eg | Eg]; subst g.
    + replace ([1] *> [0]^^1 *> [1]^^7 *> [0;1] *> r') with ([1;0] *> [1]^^7 *> [0;1] *> r') by reflexivity.
      fol coll_7_1. rewrite <- Er'. exact (Hcore (mur_reveil B L j 7 1 <* [0])).
    + replace ([1] *> [0]^^3 *> [1]^^7 *> [0;1] *> r') with ([1;0;0;0] *> [1]^^7 *> [0;1] *> r') by reflexivity.
      replace (j + 2) with (S (S j)) by lia.
      replace (rstack L B <* [1] <* [0;1;1]^^(S (S j))) with (rstack L B <* [1] <* [0;1;1]^^j <* [0;1;1] <* [0;1;1]) by eqs.
      fol coll_7_3. rewrite <- Er'. exact (Hcore (mur_reveil B L j 7 3 <* [0])).
  - (* c = 2 : (011)^j puis 1 1 *)
    rewrite qz_eq. replace (2 + 3 * j) with (S (1 + 3 * j)) by lia.
    fol (rsList L HL). fol startA.
    replace ([1]^^(S (1 + 3 * j)) *> [0]^^g *> [1]^^7 *> blocks F' *> qz cF 0 n r)
      with ([1]^^(3 * j) *> [1;1] *> [0]^^g *> [1]^^7 *> blocks F' *> qz cF 0 n r)
      by (replace (S (1 + 3 * j)) with (3 * j + 2) by lia; rewrite lpow_add; eqs).
    fol rsB. rewrite Er'.
    destruct Hg as [Eg | Eg]; subst g.
    + replace ([1;1] *> [0]^^2 *> [1]^^7 *> [0;1] *> r') with ([1;1;0;0] *> [1]^^7 *> [0;1] *> r') by reflexivity.
      fol coll_2_2. rewrite <- Er'. exact (Hcore (mur_reveil B L j 2 2 <* [0])).
    + replace ([1;1] *> [0]^^3 *> [1]^^7 *> [0;1] *> r') with ([1;1;0;0;0] *> [1]^^7 *> [0;1] *> r') by reflexivity.
      fol coll_2_3. rewrite <- Er'. exact (Hcore (mur_reveil B L j 2 3 <* [0])).
Qed.

(* Toute collision (regle A, ou regle B emboitee) : recurrence sur coll, le cas B etant le demi-tour de Regles.coreB_g
   (rsEnd, turn0) qui gele P et m 1 sous la forme rstack (P ++ [m; 1]). *)
Lemma core_coll c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n n' r :
  headok F' ->
  (forall V, V <* [0] {{A}}> blocks F' *> qz cF 0 n r -->* V <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r) ->
  forall B, B {{A}}> blocks L *> qz c j g ([1]^^7 *> blocks F' *> qz cF 0 n r) -->*
  mur_reveil B L' j' c g <* [0] <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r.
Proof.
  intros HF Hcore. induction Hc as [L j HL | P m X j L' j' HP Hc IH]; intros B.
  - apply core_coll_A; assumption.
  - rewrite blocks_app_r, blocks_cons.
    destruct (bump_shape_g c X j g ([1]^^7 *> blocks F' *> qz cF 0 n r)) as [R' [E1 E2]]. rewrite E1.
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
    rewrite mur_reveil_app, <- app_assoc. cbn [app]. apply evstep_refl'. reflexivity.
Qed.

(* Le passage complet, de la marque de R au retour de la liste reveillee : forme a coeur abstrait. *)
Theorem coll_passage W c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n n' r :
  headok F' ->
  (forall V, V <* [0] {{A}}> blocks F' *> qz cF 0 n r -->* V <{{A}} [1;1;1;1] *> blocks F1 *> qz cF 0 n' r) ->
  retour_g W c L j g ([1]^^7 *> blocks F' *> qz cF 0 n r) -->+
  retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' c g) cF F1 0 n' r.
Proof.
  intros HF Hcore.
  destruct (offset_pos c (regulier_offset c g Hr)) as [c' Ec].
  unfold retour_g at 1. rewrite (qz_eq c j g).
  replace (c + 3 * j) with (S (c' + 3 * j)) by lia.
  destruct (shape L (c' + 3 * j) ([0]^^g *> [1]^^7 *> blocks F' *> qz cF 0 n r) (coll_headok _ _ _ _ Hc)) as [r' E].
  rewrite E. eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (S (c' + 3 * j)) with (c + 3 * j) by lia. rewrite <- (qz_eq c j g).
  replace (W <* [0;0;1;1;1]) with (W <* [1;1;1] <* [0;0]) by reflexivity.
  fol (core_coll c g Hr L j L' j' Hc F' F1 cF HcF n n' r HF Hcore). unfold retour_g. apply evstep_refl'. reflexivity.
Qed.

(* L'enonce general : pour tout passage  pas F' 0 F1 0  de la liste gelee (Regles.core_g : k <= 4 zeros consommes). *)
Theorem reveil_general W c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> 4 <= n ->
  exists k, k <= 4 /\
  retour_g W c L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
  retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' c g) cF F1 0 (n - k) r.
Proof.
  intros Hp Hn. destruct (core_g cF HcF F' 0 F1 0 Hp n r Hn) as [k [Hk Hcore]].
  exists k. split; [exact Hk |].
  replace ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) with ([1]^^7 *> blocks F' *> qz cF 0 n r)
    by (rewrite qz_eq; replace (cF + 3 * 0) with cF by lia; reflexivity).
  apply coll_passage; [exact Hr | exact Hc | exact HcF | eapply pas_headok; exact Hp | exact Hcore].
Qed.

(* Cas particulier : L sans bloc vide (coll_A). *)
Corollary reveil_nz W c g (Hr : regulier c g) L (HL : nz L) j F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> 4 <= n ->
  exists k, k <= 4 /\
  retour_g W c L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+
  retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) L j c g) cF F1 0 (n - k) r.
Proof. apply reveil_general; [exact Hr | apply coll_A, HL | exact HcF]. Qed.

(* ---------- 4. Les douze cas de ReveilF9.v comme corollaires (banc d'essai de l'enonce general) ---------- *)

(* Deux coeurs exacts (sans l'existentielle de Regles.core_g) : la regle C1 ne lit aucun zero, la regle A en lit quatre.
   Ce sont les branches C1 et A de la preuve de core_g, avec leur compte exact. *)
Lemma core_C1_exact c P (H : nz P) a b Y j n R V :
  V <* [0] {{A}}> blocks (P ++ S a :: 1%nat :: O :: S b :: Y) *> qz c j n R -->*
  V <{{A}} [1;1;1;1] *> blocks (P ++ (S a + 1 + S b) :: Y) *> qz c j n R.
Proof.
  rewrite blocks_app_r, !blocks_cons.
  fol (sweepC V P H a (3 * S b)). rewrite blocks_app_r, blocks_cons.
  replace (3 * a + 6 + 3 * S b) with (3 * (S a + 1 + S b)) by lia. fin.
Qed.

Lemma core_A_exact c (Hc : offset c) Ls (H : nz Ls) j n R V :
  V <* [0] {{A}}> blocks Ls *> qz c j (4 + n) R -->* V <{{A}} [1;1;1;1] *> blocks (Ls ++ [j]) *> qz c 0 n R.
Proof.
  rewrite (qz_4 c j (4 + n) R ltac:(lia)). replace (4 + n - 4) with n by lia.
  fol (coreA V Ls H c Hc j). rewrite blocks_app_r, blocks_cons. unfold qz. fin.
Qed.

Ltac nz_concret := repeat (apply nz_cons; split; [lia |]); constructor.
Ltac regulier_6 := left; split; [reflexivity | lia].
Ltac regulier_7 := right; left; split; [reflexivity | first [left; reflexivity | right; reflexivity]].
Ltac regulier_2 := right; right; split; [reflexivity | first [left; reflexivity | right; reflexivity]].
Ltac offset_6 := left; reflexivity.
Ltac offset_7 := right; left; reflexivity.

(* Liste gelee a : F' = 2^5 ++ [1; 0; 1; 1], cF = 6 : regle C1, F1 = 2^4 ++ [4; 1], aucun zero lu. *)
Ltac coeur_a n r := intros V; exact (core_C1_exact 6 [2;2;2;2]%nat ltac:(nz_concret) 1 0 [1%nat] 0 n r V).
(* Liste gelee b : F' = 2^9 ++ [1; 2; 1; 1], cF = 7 : regle A, F1 = F' ++ [0], quatre zeros lus. *)
Ltac coeur_b n r := intros V; exact (core_A_exact 7 ltac:(offset_7) [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat ltac:(nz_concret) 0 n r V).

Corollary reveil_c6_g0_L21_g W n r :
  retour_g W 6 [2;1]%nat 0 0 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 [2;1]%nat 0 0 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 0 6 0) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c6_g1_L21_g W n r :
  retour_g W 6 [2;1]%nat 0 1 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 [2;1]%nat 0 1 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 0 6 1) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c6_g2_L21_g W n r :
  retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 0 6 2) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c6_g3_L21_g W n r :
  retour_g W 6 [2;1]%nat 0 3 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 [2;1]%nat 0 3 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 0 6 3) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c6_g2_j2_L21_g W n r :
  retour_g W 6 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 2 6 2) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c6_g2_Lvide_g W n r :
  retour_g W 6 []%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 []%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) []%nat 0 6 2) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; constructor | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c6_g2_L4_g W n r :
  retour_g W 6 [4]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;0;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 [4]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [4]%nat 0 6 2) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c6_g2_L21_k9b_c7_g W n r :
  retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat *> [0] *> [1]^^7 *> [0]^^4 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;0;1;1;1;0;1;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 7 [2;2;2;2;2;2;2;2;2;1;2;1;1;0]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 6 [2;1]%nat 0 2 ([1]^^7 *> blocks [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat *> qz 7 0 (4 + n) r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 0 6 2) 7 [2;2;2;2;2;2;2;2;2;1;2;1;1;0]%nat 0 n r).
  apply coll_passage; [regulier_6 | apply coll_A; nz_concret | offset_7 | cbn; lia | coeur_b n r].
Qed.

Corollary reveil_c7_g1_L312_g W n r :
  retour_g W 7 [3;1;2]%nat 1 1 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;0;1;1;0;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 7 [3;1;2]%nat 1 1 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [3;1;2]%nat 1 7 1) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_7 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c7_g3_L312_g W n r :
  retour_g W 7 [3;1;2]%nat 1 3 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;0;0;1;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 7 [3;1;2]%nat 1 3 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [3;1;2]%nat 1 7 3) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_7 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c2_g2_L21_g W n r :
  retour_g W 2 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> [0] *> [1]^^6 *> [0]^^0 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 6 [2;2;2;2;4;1]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 2 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;1;0;1;1]%nat *> qz 6 0 n r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 2 2 2) 6 [2;2;2;2;4;1]%nat 0 n r).
  apply coll_passage; [regulier_2 | apply coll_A; nz_concret | offset_6 | cbn; lia | coeur_a n r].
Qed.

Corollary reveil_c2_g2_L21_k9b_c7_g W n r :
  retour_g W 2 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat *> [0] *> [1]^^7 *> [0]^^4 *> [0]^^n *> r) -->+
  retour_g (W <* [1;1;0;1;1;1;1;1;1;0;1;1;0;1;1;1;0;1;1;1;0;1;1;0;1;1;1;0;0;1;1;1]) 7 [2;2;2;2;2;2;2;2;2;1;2;1;1;0]%nat 0 (0 + n) r.
Proof.
  change (retour_g W 2 [2;1]%nat 2 2 ([1]^^7 *> blocks [2;2;2;2;2;2;2;2;2;1;2;1;1]%nat *> qz 7 0 (4 + n) r) -->+
          retour_g (mur_reveil (W <* [1;1;1] <* [0;0]) [2;1]%nat 2 2 2) 7 [2;2;2;2;2;2;2;2;2;1;2;1;1;0]%nat 0 n r).
  apply coll_passage; [regulier_2 | apply coll_A; nz_concret | offset_7 | cbn; lia | coeur_b n r].
Qed.

(* Les douze enonces de ReveilF9.v sont exactement retrouves (memes types). *)
Lemma banc_reveil :
  (forall W n r, reveil_c6_g0_L21_g W n r = reveil_c6_g0_L21 W n r -> True) /\
  (forall W n r, reveil_c2_g2_L21_k9b_c7_g W n r = reveil_c2_g2_L21_k9b_c7 W n r -> True).
Proof. split; intros; exact I. Qed.

(* ---------- 5. Le cas c = 2, g = 0 : absorption pure (egalite de rubans) ---------- *)

(* La queue 1^(2 + 3j) suivie de 1^7 est le chiffre j + 3 ; la liste gelee devient la suite de la liste de R, avec la
   queue T0 de decalage cF : un retour ordinaire, sans reveil (carte F22, « c = 2 et trou 0 : absorption sans reveil »). *)
Lemma absorption_c2_g0 W L j F' cF n r :
  retour_g W 2 L j 0 ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) = retour_g W cF (L ++ (j + 3) :: F') 0 n r.
Proof.
  unfold retour_g, qz. rewrite blocks_app_r, blocks_cons.
  replace (cF + 3 * 0) with cF by lia.
  replace (3 * (j + 3)) with ((2 + 3 * j) + 7) by lia. rewrite (lpow_add _ (2 + 3 * j) 7), Str_app_assoc.
  cbn [lpow]. reflexivity.
Qed.

(* ---------- 6. La famille prouvee reprend sur le mur neuf (F22 -> F18, enonce general) ---------- *)

Corollary reveil_famille W c g (Hr : regulier c g) L j L' j' (Hc : coll L j L' j') F' F1 cF (HcF : offset cF) n r :
  pas F' 0 F1 0 -> PM F1 0 -> 8 <= n ->
  exists W' K, MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' c g) W' /\
    retour_g W c L j g ([1]^^7 *> blocks F' *> [0] *> [1]^^cF *> [0]^^n *> r) -->+ K /\
    ( (exists Ls' j'' k', k' <= 8 /\ K = retour_g W' cF Ls' j'' (n - k') r /\ PM Ls' j'')
    \/ plongee_depuis W' K ).
Proof.
  intros Hp HPM Hn.
  destruct (reveil_general W c g Hr L j L' j' Hc F' F1 cF HcF n r Hp ltac:(lia)) as [k [Hk H1]].
  destruct (fermeture_pm_complete (mur_reveil (W <* [1;1;1] <* [0;0]) L' j' c g) cF HcF F1 0 (n - k) r HPM ltac:(lia))
    as [W' [K [HW [HK Hres]]]].
  exists W', K. split; [exact HW |]. split; [eapply progress_trans; [exact H1 | exact HK] |].
  destruct Hres as [[Ls' [j'' [k' [Hk' [EK HL]]]]] | Hpl]; [left | right; exact Hpl].
  exists Ls', j'', (k + k'). split; [lia |]. split; [| exact HL]. rewrite EK. f_equal. lia.
Qed.

(* ---------- 7. Le fond sous le mur neuf : forme deduite, vers la jonction (carte F6, F5) ---------- *)

(* Un mur  rstack L'' (B' 0 0) 1 1  (liste gelee ideale de Fond.fond_niveau posee sur le fond 0 0, mur neuf de deux
   uns) coiffe de pieces de la grammaire : depuis un debut de plongee, la tete traverse les pieces (PlongeeK.plongee_murk,
   debris qs), mange les deux uns (Regles.eat), traverse la liste gelee (Fond.plongee_debris) et touche le fond
   (Fond.fond_debris) : compteur de remontee de liste L'', queue vide, deux zeros puis les debris des pieces. *)
Lemma fond_rstack_11 B' L'' W' : MurK (rstack L'' (B' <* [0;0]) <* [1;1]) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+ B' {{A}}> [0;1;1;1;1] *> blocks L'' *> [0;0] *> debris qs *> r.
Proof.
  intros HM. destruct (plongee_murk _ W' HM) as [qs [_ Hp]]. exists qs. intros r.
  eapply evstep_progress_trans; [apply Hp |].
  eapply evstep_progress_trans; [apply (eat 1 (rstack L'' (B' <* [0;0])) ([0;0] *> debris qs *> r)) |].
  replace ([1] *> [0]^^(S 1) *> [0;0] *> debris qs *> r) with ([1] *> [0;0] *> [0;0] *> debris qs *> r) by reflexivity.
  eapply evstep_progress_trans; [apply plongee_debris |]. apply fond_debris.
Qed.

(* c = 6 : la liste gelee sous le mur neuf, selon le trou g. *)
Definition liste_reveil_6 (L : list nat) (j g : nat) : list nat :=
  match g with
  | 0%nat => L ++ [j + 3]
  | 1%nat => L ++ [j + 2; 1%nat]
  | 2%nat => L ++ [j; 1%nat; 2]
  | _ => L ++ [j; 1%nat; 1%nat; 1%nat]
  end.

Lemma mur_reveil_6 B L j g : g <= 3 -> mur_reveil B L j 6 g = rstack (liste_reveil_6 L j g) B <* [1;1].
Proof.
  intros Hg. destruct g as [|[|[|[|g]]]]; [| | | | lia].
  - apply mur_reveil_6_0.
  - apply mur_reveil_6_1.
  - apply mur_reveil_6_2.
  - apply mur_reveil_6_3.
Qed.

(* Le fond sous un mur neuf de c = 6 : la forme du fond est deduite (plus lue au banc) : compteur de remontee de liste
   liste_reveil_6 L j g sur le mur W 111, queue vide, deux zeros puis les debris des pieces du mur. *)
Theorem fond_reveil_6 W L j g W' : g <= 3 -> MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 6 g) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    W <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks (liste_reveil_6 L j g) *> [0;0] *> debris qs *> r.
Proof. intros Hg HM. rewrite (mur_reveil_6 _ _ _ _ Hg) in HM. apply (fond_rstack_11 (W <* [1;1;1])), HM. Qed.

(* c = 7 : sous le mur neuf, le chiffre gele 1, le 0 interieur, puis la liste gelee  L ++ [j + 2]  (g = 1) ou
   L ++ [j; 1; 1]  (g = 3) ; le dernier chiffre v + 1 >= 1 cede son 0 au fond interieur : la plongee s'arrete sur ce
   0 0 (Fond.fond_debris), le compteur de remontee a la liste [1] et repart sur le mur  rstack (P ++ [v]) B 1 1  ;
   la liste P ++ [v] (L et la queue j) reste enfouie, rendue par un fond ulterieur (ReveilF9.fond_D711 pour le cas concret). *)
Lemma rstack_last_S P v B : rstack (P ++ [S v]) B = rstack (P ++ [v]) B <* [1;1] <* [0].
Proof. rewrite !rstack_app. cbn [rstack lpow]. repeat rewrite Str_app_assoc. reflexivity. Qed.

Lemma fond_rstack_1_0 B' P v W' : MurK (rstack [1%nat] (rstack (P ++ [S v]) B' <* [0]) <* [1;1]) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    rstack (P ++ [v]) B' <* [1;1] {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0;0] *> debris qs *> r.
Proof.
  intros HM. rewrite rstack_last_S in HM.
  replace (rstack (P ++ [v]) B' <* [1;1] <* [0] <* [0]) with (rstack (P ++ [v]) B' <* [1;1] <* [0;0]) in HM by reflexivity.
  apply fond_rstack_11, HM.
Qed.

Theorem fond_reveil_7_1 W L j W' : MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 7 1) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    rstack (L ++ [j + 1]) (W <* [1;1;1] <* [0;0]) <* [1;1] {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0;0] *> debris qs *> r.
Proof.
  intros HM. rewrite mur_reveil_7_1 in HM. replace (j + 2) with (S (j + 1)) in HM by lia.
  apply fond_rstack_1_0, HM.
Qed.

Theorem fond_reveil_7_3 W L j W' : MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 7 3) W' ->
  exists qs, forall r, W' <{{A}} [1;0;0] *> r -->+
    rstack (L ++ [j; 1%nat; O]) (W <* [1;1;1] <* [0;0]) <* [1;1] {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0;0] *> debris qs *> r.
Proof.
  intros HM. rewrite mur_reveil_7_3 in HM.
  replace (L ++ [j; 1%nat; 1%nat]) with ((L ++ [j; 1%nat]) ++ [S O]) in HM by (rewrite <- app_assoc; reflexivity).
  replace (L ++ [j; 1%nat; O]) with ((L ++ [j; 1%nat]) ++ [O]) by (rewrite <- app_assoc; reflexivity).
  apply fond_rstack_1_0, HM.
Qed.

(* c = 2, g = 2 : le mur neuf est exactement le fond reel avec reliquat de FondReel3 (liste gelee L ++ [j], reliquat
   1^6 0, mur 1^(n0 + 1)) ; des que le mur neuf a grandi d'une piece 111 (n0 = 4 >= 3), la jonction FondReel3.fond_jonction_pm
   s'applique a tout debut de plongee de DebutComplet sur un mur de la grammaire posee dessus (il faut L sans bloc vide
   et j >= 1 pour que la liste gelee soit sans chiffre nul). Hypothese explicite : la premiere piece posee sur le mur
   neuf est 111 (cas d'un premier passage par la regle A, B ou C) ; une premiere piece mur_k ou mur_pont n'est pas couverte. *)
Lemma mur_reveil_2_2_relique W L j :
  mur_reveil (W <* [1;1;1] <* [0;0]) L j 2 2 <* [1;1;1] =
  rstack (L ++ [j]) (W <* [1;1;1] <* [0;0]) <* [1]^^6 <* [0] <* [1]^^4 <* [1].
Proof. rewrite mur_reveil_2_2. reflexivity. Qed.

Theorem fond_jonction_reveil_2_2 W L j W' c n R r : nz L -> 1 <= j ->
  MurK (mur_reveil (W <* [1;1;1] <* [0;0]) L j 2 2 <* [1;1;1]) W' -> DebutComplet c n R r ->
  exists qs r' K, r = [1;0;0] *> r' /\ W' <{{A}} r -->+ K /\ arrivee_pm (W <* [1;1;1]) 5 (debris qs *> r') K.
Proof.
  intros HL Hj HM HD. rewrite mur_reveil_2_2_relique in HM.
  apply (fond_jonction_pm W' (L ++ [j]) (W <* [1;1;1]) 4 c n R r); [| lia | exact HM | exact HD].
  apply nz_app. split; [exact HL | apply nz_cons; split; [exact Hj | constructor]].
Qed.
