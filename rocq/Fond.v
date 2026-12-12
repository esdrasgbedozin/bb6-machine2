(* Machine 2 : partie 2 (fond et remontee), travail en cours. Ce fichier est SEPARE de la chaine de la
   partie 1 (Defs ... Niveau) : il ne contient pour l'instant aucun Admitted, mais son perimetre est
   celui d'un modele idealise du fond, verifie au traceur, pas celui de la machine complete.

   Ce qui est enonce et prouve ici :
   1. [traversee_unite] : le front de plongee (tete en A sur le sommet du mur, un 1 a sa droite, puis des
      zeros) traverse un groupe "110" en 15 pas et laisse trois 1 a droite.
   2. [traversee_bloc] : il traverse un bloc gele  1 (110)^v  (la forme rstack d'un chiffre v) et laisse
      le reliquat  000 1^(3v)  : le chiffre gele est redeploye en bloc de valeur v. Pour v = 2 c'est la
      marque E2  1 110 110  et le reliquat 1^6 observe dans les notes.
   3. [plongee_debris] : il traverse toute une liste gelee  rstack Ls B  et laisse exactement
      0 0 blocks Ls  (les debris redeviennent la liste, dans le codage par valeurs).
   4. [fond_debris] : arrive sur "0 0" avec  1 0 0 blocks Ls  a droite, 9 pas suffisent pour produire la
      configuration de retour au mur  B {{A}}> 0 1111 blocks Ls ...  d'un compteur de remontee.
   5. [fond_niveau] : enchainement plongee + debris + fond depuis un debut de plongee.
   Ce qui n'est PAS prouve : la queue du compteur de remontee est vide (0 1^0, aucun offset), donc le
   theoreme [passage] ne s'applique pas tel quel au premier passage ; les obstacles qui ne sont pas de
   la forme  1 (110)^v  (reliquats 1^6 isoles, bord droit ancien) ; le fond sur ruban vide. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee.

(* ---------- Traversee d'un bloc gele par le front de plongee ---------- *)

(* Une unite "110" (lue du mur vers la tete : 0 au sommet) : 15 pas, trois 1 deposes a droite. *)
Lemma traversee_unite Y R : Y <* [0;1;1] <{{A}} [1] *> [0;0] *> R -->* Y <{{A}} [1] *> [0;0] *> [1;1;1] *> R.
Proof. execute. Qed.

Lemma traversee_v v : forall Y R,
  Y <* [0;1;1]^^v <{{A}} [1] *> [0;0] *> R -->* Y <{{A}} [1] *> [0;0] *> [1]^^(3 * v) *> R.
Proof.
  induction v as [|v IH]; intros Y R.
  - fin.
  - cbn [lpow]. rewrite Str_app_assoc. fol traversee_unite. fol IH.
    replace (3 * S v) with (3 * v + 3) by lia. rewrite lpow_add. fin.
Qed.

(* Un bloc gele  1 (110)^v  (forme rstack du chiffre v) : le front le traverse et laisse  000 1^(3v). *)
Lemma traversee_bloc v X R :
  X <* [1] <* [0;1;1]^^v <{{A}} [1] *> [0;0] *> R -->* X <{{A}} [1] *> [0;0;0] *> [1]^^(3 * v) *> R.
Proof. fol traversee_v. fol eat1. fin. Qed.

(* ---------- Les debris redeviennent la liste ---------- *)

(* La liste gelee  rstack Ls B  (chaque chiffre v devenu  1 (110)^v) est entierement traversee ; a droite
   du front il reste  0 0 blocks Ls  : la liste dans le codage par valeurs. Aucune hypothese sur Ls. *)
Theorem plongee_debris Ls : forall B R,
  rstack Ls B <{{A}} [1] *> [0;0] *> R -->* B <{{A}} [1] *> [0;0] *> blocks Ls *> R.
Proof.
  induction Ls as [|v Ls IH]; intros B R; cbn [rstack].
  - fin.
  - fol IH. fol traversee_bloc. rewrite blocks_cons. fin.
Qed.

(* ---------- Le fond : "0 0" sous le mur ---------- *)

(* Le front arrive sur le second 0 d'un "0 0", avec  1 0 0 R  a sa droite : en 9 pas la tete est sur le
   premier de ces 0 en etat A, lisant vers la droite  0 1111 R  : la forme d'un retour au mur de mur B. *)
Lemma fond_debris B R : B <* [0;0] <{{A}} [1] *> [0;0] *> R -->+ B {{A}}> [0;1;1;1;1] *> R.
Proof. execute. Qed.

(* ---------- Enchainement : debut de plongee, mur, debris, fond ---------- *)

(* Depuis un debut de plongee sur un mur de n + 2 uns pose sur la liste gelee  rstack Ls (B 0 0)  :
   la machine mange le mur, traverse les debris, et atteint la configuration de retour au mur
   B {{A}}> 0 1111 blocks Ls 0^n r  : un compteur de remontee dont la liste est l'ancienne liste Ls,
   sans queue (0 1^0) : les n zeros sont ce qu'il reste du mur mange, r ce qui suivait le mur. *)
Theorem fond_niveau Ls B n r :
  debut_plongee (rstack Ls (B <* [0;0])) (S n) r -->+ B {{A}}> [0;1;1;1;1] *> blocks Ls *> [0]^^n *> r.
Proof.
  eapply evstep_progress_trans.
  - apply (plongee_evstep (S n)).
  - replace ([0]^^(S (S n)) *> r) with ([0;0] *> [0]^^n *> r)
      by (replace (S (S n)) with (2 + n) by lia; rewrite lpow_add, Str_app_assoc; reflexivity).
    eapply evstep_progress_trans.
    + apply plongee_debris.
    + apply fond_debris.
Qed.
