(* Machine 2 : l'ensemble des rubans droits au debut d'une plongee sur W (carte F3 -> F4/F6, 10 decembre 2026).

   Les theoremes de fermeture donnent trois sources de debut de plongee sur le mur W d'origine :
   (a) une liste a bloc vide en tete (Plongee.fin_niveau_bloc_vide_g), toute liste headok, toute queue ;
   (b) la liste [1; 0] avec toute queue (DefsK.fusion_10_k_vide, m = 0, puis traversee du 111) ;
   (c) les sorties de plongee de la famille PM (PlongeeK.fermeture_pm_W, forme plongee_W).
   Dans les trois cas le ruban a droite de la tete (tete en A sur la derniere case de W) est
       1 0 0 (debris ps) r0
   ou ps est la liste des pieces du mur de la grammaire traverse (PlongeeK.debris) et r0 a l'une des deux formes :
     - reste_queue : la marque a fusionne avec la queue :  0 1^(3j') 0 1^c' 0^(n-4) R  (c' decalage) ;
     - reste_vide  : fin de niveau par bloc vide apres un retour de liste 0 :: Y :  1 1 1 1 1 R'
                     avec  blocks Y qz c j' (n - k') R = 0 1 R'  (k' <= 4 zeros consommes avant), Y headok.
   C'est l'ensemble DebutPlongee ci-dessous. Il est ce que le banc bb6/fond/ compare aux vrais rubans (passages 2 a 6).
   Les theoremes debut_famille, debut_bloc_vide, debut_10 montrent que les trois sources tombent dedans.
   fond_ideal_debut : sur le fond idealise de Fond.v (mur pose sur 0 0 rstack Ls), un tel debut de plongee mene au
   compteur de remontee  B {{A}}> 0 1111 blocks Ls 0^n0 0 0 (debris ps) r0  (mur de n0 + 2 uns).  Le fond reel (F6) n'est pas traite ici
   (voir bb6/fond/README.md pour ce que le banc montre sous le mur). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Niveau Fond PM DefsK FermetureK PlongeeK.

(* ---------- Les deux formes du reste r0 ---------- *)

(* (a) La marque a fusionne avec la queue (pont_k_vide, fusion_10_k_vide). *)
Definition reste_queue (n : nat) (R : side) (r0 : side) : Prop :=
  exists c' j', offset c' /\ r0 = [0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R.

(* (b) Fin de niveau par bloc vide apres un retour de liste 0 :: Y, Y headok (plus large que PS Y). *)
Definition reste_vide (c n : nat) (R : side) (r0 : side) : Prop :=
  exists Y j' k' R', k' <= 4 /\ headok Y /\ blocks Y *> qz c j' (n - k') R = [0;1] *> R' /\ r0 = [1;1;1;1;1] *> R'.

(* L'ensemble des rubans droits au debut d'une plongee sur W : front 1 0 0, debris d'un mur de la grammaire, reste. *)
Definition DebutPlongee (c n : nat) (R : side) (r : side) : Prop :=
  exists ps r0, r = [1;0;0] *> debris ps *> r0 /\ (reste_queue n R r0 \/ reste_vide c n R r0).

Lemma reste_plongee_debut c n R r0 : reste_plongee c n R r0 -> reste_queue n R r0 \/ reste_vide c n R r0.
Proof.
  intros [[c' [j' [Hc' E]]] | [Y [j' [k' [R' [Hk [HY [EY E]]]]]]]].
  - left. exists c', j'. auto.
  - right. exists Y, j', k', R'. repeat split; auto. apply PS_headok, HY.
Qed.

(* (c) Une plongee sur W au sens de PlongeeK.plongee_W est un debut de plongee de l'ensemble. *)
Lemma plongee_W_debut W c n R K : plongee_W W c n R K -> exists r, K = W <{{A}} r /\ DebutPlongee c n R r.
Proof.
  intros [ps [r0 [E Hr]]]. exists ([1;0;0] *> debris ps *> r0). split; [exact E |].
  exists ps, r0. split; [reflexivity | apply reste_plongee_debut, Hr].
Qed.

(* ---------- Les trois sources ---------- *)

(* (c) La famille PM : retour PM sur un mur de la grammaire, ou debut de plongee sur W dans l'ensemble. *)
Theorem debut_famille W c (Hc : offset c) Ls j n R : PM Ls j -> 4 <= n ->
  exists K, retour_g W c Ls j n R -->+ K /\
    ( (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ (exists r, K = W <{{A}} r /\ DebutPlongee c n R r) ).
Proof.
  intros HL Hn. destruct (fermeture_pm_W W c Hc Ls j n R HL Hn) as [K [HK [H | H]]].
  - exists K. auto.
  - exists K. split; [exact HK | right; apply plongee_W_debut, H].
Qed.

(* (a) Bloc vide en tete : toute liste headok, toute queue, aucun zero du contexte lu (ps = [], k' = 0). *)
Theorem debut_bloc_vide W c (Hc : offset c) Y j n R : headok Y ->
  exists r, retour_g W c (O :: Y) j n R -->+ W <{{A}} r /\ DebutPlongee c n R r.
Proof.
  intros HY. destruct (fin_niveau_bloc_vide_g W c Hc Y j n R HY) as [R' [E H]].
  exists ([1;0;0] *> debris [] *> [1;1;1;1;1] *> R'). split.
  - exact H.
  - exists (@nil piece), ([1;1;1;1;1] *> R'). split; [reflexivity |].
    right. exists Y, j, O, R'. rewrite Nat.sub_0_r.
    split; [lia |]. split; [exact HY |]. split; [exact E | reflexivity].
Qed.

(* (b) La liste [1; 0], toute queue : fusion avec la queue, plongee sur W 111 = mur_k 0 W, traversee du 111
   (debris 0 0 0 : ps = [Pk 0]), quatre zeros lus. *)
Theorem debut_10 W c (Hc : offset c) j n R : 4 <= n ->
  exists r, retour_g W c [1%nat; O] j n R -->+ W <{{A}} r /\ DebutPlongee c n R r.
Proof.
  intros Hn. destruct (fusion_10_k_vide W 0 c Hc j n R Hn) as [c' [j' [Hc' [_ H]]]].
  rewrite retour_k_1 in H.
  exists ([1;0;0] *> debris [Pk 0] *> [0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R). split.
  - eapply progress_evstep_trans; [exact H |].
    apply (plongee_pieces [Pk 0] W ([0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R)).
  - exists [Pk 0], ([0] *> [1]^^(3 * j') *> [0] *> [1]^^c' *> [0]^^(n - 4) *> R). split; [reflexivity |].
    left. exists c', j'. auto.
Qed.

(* ---------- Le fond idealise depuis l'ensemble ---------- *)

(* Si le mur W = rstack Ls (B 0 0) 1^(n0+1) 1 est pose directement sur la liste gelee (modele de Fond.v), tout debut
   de plongee de l'ensemble mene au compteur de remontee de liste Ls, suivi de n0 + 2 zeros (0^n0 puis 0 0) puis des debris et du reste. *)
Theorem fond_ideal_debut Ls B n0 c n R r : DebutPlongee c n R r ->
  exists ps r0, r = [1;0;0] *> debris ps *> r0 /\ (reste_queue n R r0 \/ reste_vide c n R r0) /\
  rstack Ls (B <* [0;0]) <* [1]^^(S n0) <* [1] <{{A}} r -->+
  B {{A}}> [0;1;1;1;1] *> blocks Ls *> [0]^^n0 *> [0;0] *> debris ps *> r0.
Proof.
  intros [ps [r0 [E Hr]]]. exists ps, r0. split; [exact E |]. split; [exact Hr |].
  subst r. apply (fond_niveau Ls B n0 ([0;0] *> debris ps *> r0)).
Qed.
