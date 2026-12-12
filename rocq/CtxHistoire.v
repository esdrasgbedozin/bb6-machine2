(* Machine 2 : le contexte droit defini par l'histoire (seance 8, 12 decembre 2026, Claude Fable 5.1).

   Assemblage.Ctx (grammaire CONTEXTE3B) admet des configurations de Inv qui s'arretent. Ici, le contexte est defini
   par ce que les plongees produisent (INVARIANT.md section 7, PlongeeK.debris, FondReel.reste_queue / reste_vide,
   FondReel2.SortieJonction) :
   - une STRATE = des zeros libres (les zeros que le compteur mort avait devant lui), l'image exacte du mur mange
     (debris ps, piece par piece : 111 -> 000, mur_k m -> 0 1^(3m) 0 0, mur_pont m -> 0 1^(3m) 0 111), le reste du
     compteur mort, puis AU MOINS 4 ZEROS (ce que montrent les 44 981 vrais contextes ; la theorie prouvee ne donne
     que n - 4 >= 0 : voir le rapport de la seance 8) ;
   - un RESTE = liste figee  1^7 blocks Y 0 q  d'une liste 0 :: 1 :: Y morte par bloc vide (Y non vide, PS (1 :: Y) ;
     la marque fondue est 1^(4 + 3 y1) et y1 = 1 dans toute la realite), ou queue fusionnee  0 1^(3m) 0 1^c  (c decalage
     6, 7 ou 2, sans j), ou sortie de jonction d'une liste [1] : 1^7.
   Retire par rapport a Assemblage.Ctx : les restes de jonction 1^4 et 1^(5+m) (jamais vus), les listes figees a liste
   vide ou a marque fondue autre que 1^7, les queues decalees dans reste_queue, l'image « large ».
   Miroir Python : bb6/invariant/histoire/histoire.py (grammaire HISTOIRE4). Ce fichier est compile apres Assemblage.v
   et ne le modifie pas. Rien ici ne dit que CtxH est sur : c'est le banc exhaustif (bb6/invariant/histoire/) qui juge. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs PM DefsK PlongeeK Assemblage.

(* ---------- Le reste d'un compteur mort ---------- *)
Inductive ResteH : list Sym -> Prop :=
| RH_figee Y q : PS (1%nat :: Y) -> Y <> [] -> Queue q -> ResteH ([1]^^7 ++ blocks Y ++ [0] ++ q)
| RH_queue m c : offset c -> ResteH ([0] ++ [1]^^(3 * m) ++ [0] ++ [1]^^c)
| RH_j7 : ResteH ([1]^^7).

(* ---------- Le mot du contexte : la pile des strates ---------- *)
Inductive CtxHW : list Sym -> Prop :=
| CH_fin a ps : CtxHW ([0]^^a ++ debris ps)
| CH_strate a ps b w : ResteH b -> CtxHW w -> CtxHW ([0]^^a ++ debris ps ++ b ++ [0]^^4 ++ w).

(* Le contexte d'un compteur qui a n zeros devant lui, puis R (meme forme que Assemblage.Ctx). *)
Definition CtxH (n : nat) (R : side) : Prop := exists w, CtxHW ([0]^^n ++ w) /\ R = w *> const 0.

(* ---------- Lemmes de base ---------- *)
Lemma CtxHW_nil : CtxHW [].
Proof. exact (CH_fin 0 []). Qed.

Lemma CtxHW_zeros a : CtxHW ([0]^^a).
Proof. assert (H := CH_fin a []). cbn [debris] in H. rewrite app_nil_r in H. exact H. Qed.

Lemma CtxH_vide n : CtxH n (const 0).
Proof. exists (@nil Sym). split; [rewrite app_nil_r; exact (CtxHW_zeros n) | reflexivity]. Qed.

(* Ajouter un zero devant garde un contexte (les zeros de tete d'une strate sont libres). *)
Lemma CtxHW_plus u : CtxHW u -> CtxHW (0 :: u).
Proof.
  intros H. destruct H as [a ps | a ps b w Hb Hw].
  - exact (CH_fin (S a) ps).
  - exact (CH_strate (S a) ps b w Hb Hw).
Qed.

Lemma CtxH_plus n R : CtxH n R -> CtxH (S n) R.
Proof. intros [w [Hw E]]. exists w. split; [| exact E]. cbn [lpow app]. apply CtxHW_plus. exact Hw. Qed.

Lemma CtxH_plus_k k n R : CtxH n R -> CtxH (n + k) R.
Proof.
  induction k as [| k IH]; intros H.
  - rewrite Nat.add_0_r. exact H.
  - replace (n + S k) with (S (n + k)) by lia. apply CtxH_plus, IH, H.
Qed.

(* Un reste suivi d'au moins 4 zeros puis d'un contexte est un contexte (analogue de PhiObstacle.Ctx_reste). *)
Lemma CtxH_reste n b m R : ResteH b -> CtxH m R -> CtxH n (b *> [0]^^(4 + m) *> R).
Proof.
  intros Hb [w [Hw E]]. exists (b ++ [0]^^(4 + m) ++ w). split.
  - assert (H := CH_strate n [] b ([0]^^m ++ w) Hb Hw). cbn [debris app] in H.
    rewrite lpow_add. repeat rewrite <- app_assoc in *. exact H.
  - subst R. repeat rewrite Str_app_assoc. reflexivity.
Qed.

(* L'image d'un mur mange, devant un contexte, est un contexte (c'est ce qu'une plongee laisse). *)
Lemma CtxH_debris n ps b m R : ResteH b -> CtxH m R -> CtxH n (debris ps *> b *> [0]^^(4 + m) *> R).
Proof.
  intros Hb [w [Hw E]]. exists (debris ps ++ b ++ [0]^^(4 + m) ++ w). split.
  - assert (H := CH_strate n ps b ([0]^^m ++ w) Hb Hw).
    rewrite lpow_add. repeat rewrite <- app_assoc in *. exact H.
  - subst R. repeat rewrite Str_app_assoc. reflexivity.
Qed.

(* Les debris des pieces 111 sont des zeros : une plongee a travers p pieces 111 ne change pas le contexte, a part
   les zeros. *)
Lemma debris_111 p : debris (repeat P111 p) = [0]^^(3 * p).
Proof.
  induction p as [| p IH]; [reflexivity |].
  cbn [repeat debris debris_piece]. rewrite IH.
  replace (3 * S p) with (3 * p + 3) by lia. rewrite lpow_add. reflexivity.
Qed.

(* ---------- Ce qui n'est pas prouve ici ----------
   Retirer un zero de tete (CtxHW (0 :: 0 :: v) -> CtxHW (0 :: v)) est vrai SAUF devant une queue fusionnee a m = 0
   (0 0 1^c : le premier zero fait partie du reste), meme point delicat que Passage.Ctx_4_1 ; l'enonce exact et sa
   preuve (par inversion sur la strate de tete, tout debris commencant par un zero) restent a ecrire. *)
