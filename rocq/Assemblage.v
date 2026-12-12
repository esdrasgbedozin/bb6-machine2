(* Machine 2 : squelette du theoreme final (carte F17), 11 decembre 2026 (Claude Opus 5.5, sans Fable).

   But (demande d'Esdras) : ecrire l'invariant global comme un predicat Rocq et faire de chaque piece manquante une
   HYPOTHESE NOMMEE (section Rocq, aucun Admitted). Le theoreme final est alors prouve pour de bon a partir de ces
   hypotheses : la liste exacte de ce qui reste est la liste des hypotheses (Print Assumptions les montre comme
   premisses du theoreme, pas comme axiomes).

   L'invariant (INVARIANT.md, versions 2 et 3) :
   - GAUCHE : un mur de la grammaire, pose sur le ruban vide : pieces MurK (111, mur_k m, mur_pont m) et couches de
     reveil (ReveilIrregulier.mur_reveil_m, loi D_m, pour les 8 cas reguliers) ;
     (la regle de budget des couches est RETIREE, decision d'Esdras du 11 decembre au soir : les couches jeunes
     recouvertes sont acceptees, le cas p < 5 est traite dans la fleche de jonction ; couche-jeune.md) ;
   - DROITE : un compteur (marque k + 1 >= 1, liste PS0, queue de decalage 6, 7 ou 2, au moins 4 zeros) ou un compteur
     de remontee a queue vide, puis un contexte droit (predicat Ctx : la pile des niveaux morts reecrits sur place,
     INVARIANT.md section 7, grammaire elargie CONTEXTE3B ; encore a ecrire en Rocq).
   Les etats intermediaires (collision en cours, debut de plongee) font partie du predicat P de la recurrence : chaque
   fleche va d'un etat de P a un autre en au moins un pas. *)

From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs PM DefsK FermetureK PlongeeK FondReel FondReel2 Phi ReveilGeneral ReveilIrregulier.

(* ---------- La gauche : murs de la grammaire et couches de reveil ---------- *)
Inductive Gauche : side -> Prop :=
| G_vide : Gauche (const 0)
| G_piece : forall W p, Gauche W -> Gauche (pose p W)
| G_couche : forall W mm L j c g, Gauche W -> regulier c g ->
    Gauche (mur_reveil_m mm (W <* [1;1;1] <* [0;0]) L j c g).

(* Le mur de Phi (1^165 sur le ruban vide) est dans la grammaire : 55 pieces 111. *)
Lemma Gauche_pieces_111 n : Gauche (const 0 <* [1]^^(3 * n)).
Proof.
  induction n as [| n IH].
  - exact G_vide.
  - replace (3 * S n) with (3 + 3 * n) by lia.
    rewrite lpow_add, Str_app_assoc.
    exact (G_piece _ P111 IH).
Qed.


(* ---------- Le contexte droit (INVARIANT.md section 7, grammaire CONTEXTE3B de bb6/invariant/inv3.py) ----------
   Mot droit, lu depuis la tete, apres le compteur : des « images » de murs manges (des zeros, et des suites de uns de
   longueur multiple de 3 precedees d'un zero), separant des restes de compteurs morts : liste figee (marque fondue
   1^(3m+4), m >= 1, blocs, queue), queue fusionnee (0 1^(3m) 0 queue), restes de jonction (1^7, 1^4, 1^(5+m)).
   Les queues sont 1^(c + 3j) avec c = 6, 7 ou 2. *)
Inductive Queue : list Sym -> Prop :=
| Q6 j : Queue ([1]^^(6 + 3 * j))
| Q7 j : Queue ([1]^^(7 + 3 * j))
| Q2 j : Queue ([1]^^(2 + 3 * j)).

Inductive Image : list Sym -> Prop :=
| Im_vide : Image []
| Im_zero w : Image w -> Image (0 :: w)
| Im_ilot m w : Image w -> Image ([0] ++ [1]^^(3 * S m) ++ w).

Inductive Reste : list Sym -> Prop :=
| R_figee m L q : Queue q -> Reste ([1]^^(4 + 3 * S m) ++ blocks L ++ [0] ++ q)
| R_queue m q : Queue q -> Reste ([0] ++ [1]^^(3 * m) ++ [0] ++ q)
| R_j7 : Reste ([1]^^7)
| R_j4 : Reste ([1]^^4)
| R_j5 m : Reste ([1]^^(5 + m)).

Inductive CtxW : list Sym -> Prop :=
| C_fin w : Image w -> CtxW w
| C_suite a b w : Image a -> Reste b -> CtxW w -> CtxW (a ++ b ++ w).

(* Le contexte d'un compteur qui a n zeros devant lui, puis R. *)
Definition Ctx (n : nat) (R : side) : Prop := exists w, CtxW ([0]^^n ++ w) /\ R = w *> const 0.

Lemma Ctx_vide n : Ctx n (const 0).
Proof.
  exists (@nil Sym). split.
  - apply C_fin. rewrite app_nil_r. induction n as [| n IH]; [exact Im_vide | exact (Im_zero _ IH)].
  - reflexivity.
Qed.

(* Debut de plongee (11 decembre, soir) : la tete en A sur le haut d'un mur de la grammaire, le ruban droit est celui
   d'un debut de plongee (FondReel2.DebutComplet : front 1 0 0, debris des pieces mangees, reste du compteur mort, ou
   sortie de jonction), et le contexte du compteur mort est dans la grammaire. L'entree sur le ruban vide (Phi, Phi
   avec obstacle) est la suite d'une telle plongee : elle est dans la fleche H_plongee. *)
Definition Plongee (c : Q * tape) : Prop :=
  exists W r cc n R, c = (W <{{A}} r) /\ Gauche W /\ offset cc /\ DebutComplet cc n R r /\ Ctx n R.

(* ---------- L'invariant ---------- *)
Definition InvCompteur (c : Q * tape) : Prop :=
  exists W k cc L j n R, c = retour_k W (S k) cc L j n R /\ Gauche W /\ offset cc /\ PS0 L /\
    4 <= n /\ Ctx n R.

Definition InvRemontee (c : Q * tape) : Prop :=
  exists W L n R, c = (W {{A}}> [0;1;1;1;1] *> blocks L *> [0]^^n *> R) /\ Gauche W /\ 4 <= n /\ Ctx n R.

(* Collision en cours : un compteur a moins de 4 zeros d'un obstacle du contexte. Le contexte est lu avec au moins un
   zero devant (Ctx (S g) R) : un ilot d'image a besoin de son zero de tete, et a 0 zero de l'obstacle Ctx 0 R serait
   faux (remarque de la seance Fable 5, 11 decembre) ; cela elargit Collision, donc rend H_collision plus exigeante. *)
Definition Collision (c : Q * tape) : Prop :=
  exists W k cc L j g R, c = retour_k W (S k) cc L j g R /\ g <= 3 /\ Gauche W /\ offset cc /\
    PS0 L /\ Ctx (S g) R.

Definition Inv (c : Q * tape) : Prop := InvCompteur c \/ InvRemontee c.

(* Le predicat de la recurrence. *)
Definition P (c : Q * tape) : Prop := Inv c \/ Collision c \/ Plongee c.

(* ---------- Premier domino (F16), prouve par calcul fixe (11 decembre, soir) ----------
   Depuis le ruban vide, le premier retour au mur est au pas 386 (releve du simulateur hybride) : mur de 3 uns, marque 1,
   liste [3; 0], queue T0 de decalage 6, puis le ruban vide. Il est dans l'invariant. *)
Lemma zeros_vide n : [0]^^n *> const 0 = const 0.
Proof.
  induction n as [| n IH]; [reflexivity |].
  cbn [lpow]. rewrite Str_app_assoc, IH. symmetry. apply const_unfold.
Qed.

Theorem premier_retour_0 : c0 -->+ retour_k (const 0 <* [1;1;1]) 1 6 [3; O] 0 0 (const 0).
Proof. unfold retour_k, qz. calcul_fixe 385. Qed.

Theorem premier_retour : c0 -->+ retour_k (const 0 <* [1;1;1]) 1 6 [3; O] 0 4 (const 0).
Proof.
  replace (retour_k (const 0 <* [1;1;1]) 1 6 [3; O] 0 4 (const 0))
    with (retour_k (const 0 <* [1;1;1]) 1 6 [3; O] 0 0 (const 0)).
  - exact premier_retour_0.
  - unfold retour_k, qz. rewrite (zeros_vide 4), (zeros_vide 0). reflexivity.
Qed.

Lemma premier_domino : exists c, c0 -->* c /\ Inv c.
Proof.
  exists (retour_k (const 0 <* [1;1;1]) 1 6 [3; O] 0 4 (const 0)). split.
  - apply progress_evstep, premier_retour.
  - left. unfold InvCompteur. exists (const 0 <* [1;1;1]). exists O. exists 6. exists [3; O]. exists O. exists 4.
    exists (const 0). repeat split.
    + exact (G_piece _ P111 G_vide).
    + left. reflexivity.
    + left. apply (PS_intro [3] [O]).
      * constructor; [lia | constructor].
      * apply PR_sub, PS_nil.
      * intros _; discriminate.
    + lia.
    + apply Ctx_vide.
Qed.

Section Assemblage.

(* ---------- Les pieces qui manquent, une hypothese par fleche ---------- *)

(* F18, F19, F21 : un passage depuis un compteur de l'invariant. Prouve pour la liste (FermetureK.fermeture_k,
   fermeture_pm_complete : retour PM sur un mur MurK, ou debut de plongee) ; reste a prouver : Gauche
   preservee par une piece (MurK), Ctx inchange, et le cas ou il reste moins de 4 zeros (alors : Collision). *)
Hypothesis H_F18_passage : forall c, InvCompteur c -> exists c', c -->+ c' /\ (Inv c' \/ Collision c' \/ Plongee c').

(* F7, F8, F10, F22 (et cas irreguliers, Table11) : une collision mene a un etat de P. Prouve : reveils reguliers a
   marques quelconques (ReveilIrregulier.reveil_k_m), relecture d'un reliquat c = 6 (Collision6), vestige
   (VestigeF8), absorption c = 2 trou 0 ; reste : reliquats c = 7 et c = 2 (F7), naissances de c = 2 (F10), cas
   irreguliers de F22 (phase d'absorption), listes a regle C ou sans passage, et le lien avec Ctx (le contexte du
   compteur reveille est ce qui suivait la liste figee). *)
Hypothesis H_collision : forall c, Collision c -> exists c', c -->+ c' /\ P c'.

(* F2, F3, F4, F6, F12 : une plongee mene a un compteur de remontee (fond sur une couche) ou a Phi (ruban vide).
   Prouve : plongee a travers MurK (PlongeeK.plongee_murk), fonds sur les couches regulieres (ReveilGeneral.fond_*,
   BudgetPetit.fond_plein_exact), Phi par calcul fixe (Phi.phi) ; reste : les couches D_m (m <> 2) et c = 7, c = 2 en
   general, les 220 zeros de Phi a toute plongee jusqu'au ruban vide (Budget.phi_219 ne couvre que le niveau qui suit
   Phi), et l'ecriture de Plongee. *)
Hypothesis H_plongee : forall c, Plongee c -> exists c', c -->+ c' /\ P c'.

(* F5 (jonction) : un compteur de remontee a queue vide mene a un compteur de l'invariant ou a une plongee, quel que
   soit le nombre p de pieces 111 au-dessus de la couche mangee (analyse complete selon p, decision d'Esdras du
   11 decembre) : p >= 5 : jonction prouvee pour c = 6 (Budget.fond_jonction_reveil_6_pm) ; p < 5 : couche jeune,
   recouverte ou consommee par sa propre plongee (BudgetPetit pour les morts par [0], bloc vide, [1, 0] ; banc
   couche-jeune.md pour les couches recouvertes : seance Fable 5). Reste : couches c = 7 et c = 2, c = 6 trou 2 ou 3
   avec queue 0, couches jeunes recouvertes (p < 5) en Rocq. *)
Hypothesis H_F5_remontee : forall c, InvRemontee c -> exists c', c -->+ c' /\ P c'.

(* ---------- Le theoreme final, a partir des hypotheses ---------- *)
Lemma P_progresse : forall c, P c -> exists c', P c' /\ c -->+ c'.
Proof.
  intros c [[Hc | Hc] | [Hc | Hc]].
  - destruct (H_F18_passage c Hc) as [c' [Hrun [Hi | [Hco | Hp]]]];
      exists c'; split; [unfold P; tauto | exact Hrun | unfold P; tauto | exact Hrun | unfold P; tauto | exact Hrun].
  - destruct (H_F5_remontee c Hc) as [c' [Hrun HP]]. exists c'. split; assumption.
  - destruct (H_collision c Hc) as [c' [Hrun HP]]. exists c'. split; assumption.
  - destruct (H_plongee c Hc) as [c' [Hrun HP]]. exists c'. split; assumption.
Qed.

Theorem machine2_ne_s_arrete_pas : ~ halts tm c0.
Proof.
  destruct premier_domino as [c [Hrun HInv]].
  apply (multistep_nonhalt tm c0 c Hrun).
  apply (progress_nonhalt tm P c P_progresse).
  unfold P. left. exact HInv.
Qed.

End Assemblage.

(* Hors de la section, le theoreme prend les quatre hypotheses restantes en premisses (les predicats Ctx et Plongee sont definis) :
   Print Assumptions machine2_ne_s_arrete_pas  doit repondre « Closed under the global context ». *)
