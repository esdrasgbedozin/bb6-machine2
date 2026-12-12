(* Machine 2 : l'ensemble des debuts de plongee complete (carte F3 -> F4/F6 et F5, 10 decembre 2026, suite).

   Resultat du banc bb6/fond/ (passages 2 a 6) : les 20 debuts de plongee « hors definition » de la premiere
   seance (fronts  1 0 0 1 1  et  1 0 0 1^7) ne sont PAS des plongees de jonction : ce sont les fins de niveau de
   la liste [1; 0] (Plongee.fin_niveau_10_c7_g pour c = 7, fin_niveau_10_g pour c = 6), relevees deux pas de
   plongee apres Regles.tailA, dans la pile compressee  1 (011)^j' 111  et avant que le front atteigne le mur de la
   grammaire. Le mecanisme est connu (DefsK.fusion_10_k_vide, FondReel.debut_10). Le mur de la grammaire etait
   ici  W 0 11 0 1^32 0 11 0 11  (pieces Pk 2, P111 x 9, Pk 2 sur un mur W termine par 1^125) : le debut de plongee
   sur W lui-meme est dans DebutPlongee (theoreme debut_10_murk ci-dessous), ce que le banc en mode « long »
   verifie (bb6/fond/README.md).

   Ce fichier ajoute :
   1. DebutPlongee est ferme par la traversee des murs de la grammaire (DebutPlongee_murk) : un debut de plongee
      sur un mur W' de la grammaire posee sur W est un debut de plongee sur W, debris concatenes (debris_app).
   2. Les trois sources de FondReel relues sur un mur de la grammaire : debut_10_murk, debut_bloc_vide_murk.
   3. Les sorties de la jonction (carte F5) avec le ruban droit EXACT :
      - jonction_1_debut : liste [1] a queue vide, front  1 0 0 1^7 0^(n-6) r  (deux pas de plongee apres
        Jonction.jonction_1) ;
      - fond_liste_vide_exact, fond_tete_vide_exact : liste vide ou bloc vide en tete a queue vide, front
        1 0 0 1111 0 ...  ou  1 0 0 1111 1^(m+1) ...  (Plongee.bloc_vide_tete, JonctionMoule.bloc_vide_tete0) ;
      - liste_1_debut, vide_T1_debut : liste [1] T0 et liste vide T1 (queue de decalage 6) : un ou deux passages
        puis la fin de niveau [1; 0] : debut de plongee sur W dans DebutPlongee (budget de 4 ou 8 zeros).
   L'ensemble complete est DebutComplet : DebutPlongee (avec au plus 8 zeros consommes) ou l'une des trois formes
   exactes de SortieJonction. Le fond reel (F6) n'est pas traite ici. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Plongee Niveau Fond Jonction JonctionMoule PM DefsK FermetureK PlongeeK FondReel.

(* ---------- 1. Fermeture de DebutPlongee par les murs de la grammaire ---------- *)

(* Les debris d'une concatenation de pieces : ceux des pieces interieures (qs) d'abord. *)
Lemma debris_app ps qs : debris (ps ++ qs) = debris qs ++ debris ps.
Proof.
  induction ps as [|p ps IH]; cbn [debris app].
  - rewrite app_nil_r. reflexivity.
  - rewrite IH, <- app_assoc. reflexivity.
Qed.

(* Un debut de plongee de l'ensemble sur un mur W' de la grammaire posee sur W mene a un debut de plongee de
   l'ensemble sur W (PlongeeK.plongee_murk : le front  1 0 0  traverse chaque piece et laisse ses debris). *)
Theorem DebutPlongee_murk W W' c n R r : MurK W W' -> DebutPlongee c n R r ->
  exists r', W' <{{A}} r -->* W <{{A}} r' /\ DebutPlongee c n R r'.
Proof.
  intros HM [ps [r0 [E Hr]]]. destruct (plongee_murk W W' HM) as [qs [_ Hp]].
  exists ([1;0;0] *> debris (ps ++ qs) *> r0). split.
  - subst r. rewrite debris_app, Str_app_assoc. apply Hp.
  - exists (ps ++ qs), r0. split; [reflexivity | exact Hr].
Qed.

(* ---------- 2. Les sources de FondReel sur un mur de la grammaire ---------- *)

(* La liste [1; 0] (toute queue) sur un mur de la grammaire : debut de plongee sur W dans l'ensemble.
   C'est le cas des 20 debuts de plongee « hors definition » du banc (c = 6 : front 1 0 0 1^7 ; c = 7 : 1 0 0 1 1). *)
Theorem debut_10_murk W W' c (Hc : offset c) j n R : MurK W W' -> 4 <= n ->
  exists r, retour_g W' c [1%nat; O] j n R -->+ W <{{A}} r /\ DebutPlongee c n R r.
Proof.
  intros HM Hn. destruct (debut_10 W' c Hc j n R Hn) as [r1 [H1 D1]].
  destruct (DebutPlongee_murk W W' c n R r1 HM D1) as [r [H2 D2]].
  exists r. split; [eapply progress_evstep_trans; [exact H1 | exact H2] | exact D2].
Qed.

(* Bloc vide en tete sur un mur de la grammaire. *)
Theorem debut_bloc_vide_murk W W' c (Hc : offset c) Y j n R : MurK W W' -> headok Y ->
  exists r, retour_g W' c (O :: Y) j n R -->+ W <{{A}} r /\ DebutPlongee c n R r.
Proof.
  intros HM HY. destruct (debut_bloc_vide W' c Hc Y j n R HY) as [r1 [H1 D1]].
  destruct (DebutPlongee_murk W W' c n R r1 HM D1) as [r [H2 D2]].
  exists r. split; [eapply progress_evstep_trans; [exact H1 | exact H2] | exact D2].
Qed.

(* ---------- 3. Les sorties de la jonction avec le ruban droit exact ---------- *)

(* Les trois formes exactes du ruban droit (tete sur la derniere case du mur) a la sortie de la jonction. *)
Definition SortieJonction (rr : side) : Prop :=
  (exists n r, 6 <= n /\ rr = [1;0;0] *> [1]^^7 *> [0]^^(n - 6) *> r)
  \/ (exists r, rr = [1;0;0;1;1;1;1;0] *> r)
  \/ (exists m r, rr = [1;0;0;1;1;1;1] *> [1]^^(S m) *> r).

(* Liste [1] a queue vide (Jonction.jonction_1) : deux pas de plongee de plus, le front est  1 0 0 1^7. *)
Theorem jonction_1_debut B n r : 6 <= n ->
  B {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0]^^n *> r -->+
  B <* [1;1;1;1;1] <{{A}} [1;0;0] *> [1]^^7 *> [0]^^(n - 6) *> r.
Proof.
  intros Hn. eapply progress_evstep_trans; [apply jonction_1, Hn |].
  replace (B <* [1;1;1;1;1;1;1]) with (B <* [1;1;1;1;1] <* [1]^^1 <* [1]) by reflexivity.
  fol (eat 1). fin.
Qed.

Corollary jonction_1_sortie B n r : 6 <= n ->
  exists rr, B {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0]^^n *> r -->+ B <* [1;1;1;1;1] <{{A}} rr /\ SortieJonction rr.
Proof.
  intros Hn. exists ([1;0;0] *> [1]^^7 *> [0]^^(n - 6) *> r). split; [apply jonction_1_debut, Hn |].
  left. exists n, r. auto.
Qed.

(* Marque suivie de  0 0  puis d'une case s : le ruban droit exact selon s (JonctionMoule.tete_vide, precise). *)
Lemma tete_vide_exact B s R1 :
  exists rr, B {{A}}> [0;1;1;1;1;0;0] *> (s >> R1) -->+ B <{{A}} rr /\ SortieJonction rr.
Proof.
  destruct s.
  - exists ([1;0;0;1;1;1;1;0] *> R1). split; [apply (bloc_vide_tete0 B R1) |].
    right. left. exists R1. reflexivity.
  - exists ([1;0;0;1;1;1;1] *> [1]^^(S 0) *> R1). split; [apply (bloc_vide_tete B 0 R1) |].
    right. right. exists O, R1. reflexivity.
Qed.

(* Liste a bloc vide en tete, a queue vide (JonctionMoule.fond_tete_vide, ruban exact). *)
Theorem fond_tete_vide_exact B Y X' :
  exists rr, B {{A}}> [0;1;1;1;1] *> blocks (O :: Y) *> (0 >> X') -->+ B <{{A}} rr /\ SortieJonction rr.
Proof.
  destruct Y as [|y Y'].
  - remember X' as S0. destruct S0 as [s R1].
    change ([0;1;1;1;1] *> blocks [O] *> (0 >> (s >> R1))) with ([0;1;1;1;1;0;0] *> (s >> R1)).
    apply tete_vide_exact.
  - rewrite blocks_cons, blocks_cons.
    remember ([1]^^(3 * y) *> blocks Y' *> (0 >> X')) as S0. destruct S0 as [s R1].
    change ([0;1;1;1;1] *> [0] *> [1]^^(3 * 0) *> [0] *> (s >> R1)) with ([0;1;1;1;1;0;0] *> (s >> R1)).
    apply tete_vide_exact.
Qed.

(* Liste vide a queue vide (JonctionMoule.fond_liste_vide, ruban exact) : front  1 0 0 1111 0^(n-2) r. *)
Theorem fond_liste_vide_exact B n r : 3 <= n ->
  B {{A}}> [0;1;1;1;1] *> blocks [] *> [0]^^n *> r -->+ B <{{A}} [1;0;0;1;1;1;1;0] *> [0]^^(n - 3) *> r.
Proof.
  intros Hn. cbn [blocks].
  replace ([0]^^n *> r) with ([0;0] *> (0 >> ([0]^^(n - 3) *> r)))
    by (rewrite (zeros_split 3 n r); [reflexivity | lia]).
  replace ([] *> [0;0] *> (0 >> ([0]^^(n - 3) *> r))) with ([0;0] *> (0 >> ([0]^^(n - 3) *> r))) by reflexivity.
  apply (bloc_vide_tete0 B ([0]^^(n - 3) *> r)).
Qed.

Corollary fond_liste_vide_sortie B n r : 3 <= n ->
  exists rr, B {{A}}> [0;1;1;1;1] *> blocks [] *> [0]^^n *> r -->+ B <{{A}} rr /\ SortieJonction rr.
Proof.
  intros Hn. exists ([1;0;0;1;1;1;1;0] *> [0]^^(n - 3) *> r). split; [apply fond_liste_vide_exact, Hn |].
  right. left. exists ([0]^^(n - 3) *> r). reflexivity.
Qed.

(* Liste [1] T0 (decalage 6) : un passage (regle A) donne [1; 0] T0 sur W 111, puis la fin de niveau [1; 0] :
   debut de plongee sur W, au plus 4 zeros consommes par le passage (Jonction.liste_1_plongee, ruban exact). *)
Theorem liste_1_debut W n R : 8 <= n ->
  exists k r, k <= 4 /\ retour_g W 6 [1%nat] O n R -->+ W <{{A}} r /\ DebutPlongee 6 (n - k) R r.
Proof.
  intros Hn.
  assert (Hp : pas [1%nat] O [1%nat; O] O) by (apply (pas_A [1%nat] O); repeat constructor).
  destruct (passage_g W 6 ltac:(left; reflexivity) [1%nat] O [1%nat; O] O n R Hp ltac:(lia)) as [k [Hk H1]].
  destruct (debut_10_murk W (W <* [1;1;1]) 6 ltac:(left; reflexivity) O (n - k) R
              (MurK_111 W W (MurK_refl W)) ltac:(lia)) as [r [H2 D]].
  exists k, r. split; [exact Hk |]. split; [eapply progress_trans; [exact H1 | exact H2] | exact D].
Qed.

(* Liste vide T1 (decalage 6, ce que donne la jonction pour Ls = [3]) : regle A, [1] T0, puis le cas precedent :
   debut de plongee sur W, au plus 8 zeros consommes (Jonction.vide_T1_plongee, ruban exact). *)
Theorem vide_T1_debut W n R : 12 <= n ->
  exists k r, k <= 8 /\ retour_g W 6 [] 1%nat n R -->+ W <{{A}} r /\ DebutPlongee 6 (n - k) R r.
Proof.
  intros Hn.
  assert (Hp : pas [] 1%nat [1%nat] O) by (apply (pas_A [] 1%nat); constructor).
  destruct (passage_g W 6 ltac:(left; reflexivity) [] 1%nat [1%nat] O n R Hp ltac:(lia)) as [k1 [Hk1 H1]].
  destruct (liste_1_debut (W <* [1;1;1]) (n - k1) R ltac:(lia)) as [k2 [r1 [Hk2 [H2 D1]]]].
  destruct (DebutPlongee_murk W (W <* [1;1;1]) 6 (n - k1 - k2) R r1 (MurK_111 W W (MurK_refl W)) D1) as [r [H3 D]].
  exists (k1 + k2), r. split; [lia |]. split.
  - eapply progress_trans; [exact H1 |]. eapply progress_evstep_trans; [exact H2 | exact H3].
  - rewrite Nat.sub_add_distr. exact D.
Qed.

(* ---------- L'ensemble complete ---------- *)

(* Un debut de plongee de l'ensemble (au plus 8 zeros du contexte consommes avant), ou une sortie exacte de la
   jonction. C'est l'ensemble que le banc bb6/fond/ (mode « long ») compare aux vrais rubans. *)
Definition DebutComplet (c n : nat) (R : side) (r : side) : Prop :=
  (exists k', k' <= 8 /\ DebutPlongee c (n - k') R r) \/ SortieJonction r.

Lemma DebutPlongee_complet c n R r : DebutPlongee c n R r -> DebutComplet c n R r.
Proof. intros H. left. exists O. rewrite Nat.sub_0_r. split; [lia | exact H]. Qed.

Lemma SortieJonction_complet c n R r : SortieJonction r -> DebutComplet c n R r.
Proof. intros H. right. exact H. Qed.

(* Les cinq sorties de la jonction tombent dans l'ensemble complete. *)
Theorem jonction_1_complet B n r c R : 6 <= n ->
  exists rr, B {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0]^^n *> r -->+ B <* [1;1;1;1;1] <{{A}} rr /\ DebutComplet c n R rr.
Proof.
  intros Hn. destruct (jonction_1_sortie B n r Hn) as [rr [H S]]. exists rr. split; [exact H | right; exact S].
Qed.

Theorem fond_tete_vide_complet B Y X' c n R :
  exists rr, B {{A}}> [0;1;1;1;1] *> blocks (O :: Y) *> (0 >> X') -->+ B <{{A}} rr /\ DebutComplet c n R rr.
Proof.
  destruct (fond_tete_vide_exact B Y X') as [rr [H S]]. exists rr. split; [exact H | right; exact S].
Qed.

Theorem fond_liste_vide_complet B n r c n' R : 3 <= n ->
  exists rr, B {{A}}> [0;1;1;1;1] *> blocks [] *> [0]^^n *> r -->+ B <{{A}} rr /\ DebutComplet c n' R rr.
Proof.
  intros Hn. destruct (fond_liste_vide_sortie B n r Hn) as [rr [H S]]. exists rr. split; [exact H | right; exact S].
Qed.

Theorem liste_1_complet W n R : 8 <= n ->
  exists r, retour_g W 6 [1%nat] O n R -->+ W <{{A}} r /\ DebutComplet 6 n R r.
Proof.
  intros Hn. destruct (liste_1_debut W n R Hn) as [k [r [Hk [H D]]]]. exists r. split; [exact H |].
  left. exists k. split; [lia | exact D].
Qed.

Theorem vide_T1_complet W n R : 12 <= n ->
  exists r, retour_g W 6 [] 1%nat n R -->+ W <{{A}} r /\ DebutComplet 6 n R r.
Proof.
  intros Hn. destruct (vide_T1_debut W n R Hn) as [k [r [Hk [H D]]]]. exists r. split; [exact H |].
  left. exists k. split; [lia | exact D].
Qed.
