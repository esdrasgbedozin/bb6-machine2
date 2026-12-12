(* Machine 2 : le fond sur ruban vide, « Phi » (carte F12), 10 decembre 2026, quatrieme seance du fond.

   Entree : le front de plongee (Regles.eat) arrive au bas d'un mur dont la gauche est vide :
       const 0 <{{A}} 1 0^N r        (tete en A sur le premier 0 vide, le 1 du front a droite, N zeros du mur mange, puis r).
   Tout ce qui suit est un calcul fixe de la machine (aucune regle generale) : il est prouve ici par calcul reflexif
   (TM.multistep_c evalue par vm_compute, lemme TM.multistep_c_spec), pour un contexte droit  0^n r  quelconque au-dela
   des zeros effectivement lus. Les deux enonces ont ete choisis sur le simulateur (bb6/fond/phi_sim.py) : le nombre
   de zeros lus (156, puis 220) est exact (avec un zero de moins le resultat depend de r).

   1. phi1 (etape 1 de Phi, 8798 pas, 156 zeros lus) : debordement de 24 cases a gauche, puis
          1^24 0 0 (1 110 110)^3 1^6 0 1^101 A> 0 1111 blocks [1; 4; 0] 0 1^2 0^n r
      c'est-a-dire  retour_g Wphi 2 [1; 4; 0] 0 n r  avec
          Wphi = rstack [2; 2; 2] (const 0 <* 1^24 <* [0; 0]) <* 1^6 <* [0] <* 1^100 <* [1]   (Wphi_forme, par reflexivite).
      C'est exactement la forme du fond reel de FondReel3 (liste gelee rstack Ls (B 0 0) avec Ls = [2; 2; 2] sans
      chiffre nul, reliquat 1^6, mur d'origine 1^(n0 + 1) avec n0 = 100, B = const 0 <* 1^24) : pour le niveau que Phi
      demarre, l'hypothese de forme de FondReel3.fond_jonction_pm est dechargee (phi1_fond_jonction). La liste [1; 4; 0]
      est dans PM (phi1_PM) : la famille (FermetureK.fermeture_pm_complete) prend le relais.
   2. phi (Phi complet, 41380 pas, 220 zeros lus) : etape 1, niveau de la liste [1; 4; 0] (8 passages, E1, E2 bloque),
      plongee a travers le mur de 125, le reliquat et la liste gelee, fond (FondReel3.fond_relique : liste
      [2; 2; 2; 0; 0; 0; 1]), jonction (retour [2; 2; 0] T1 sur 1^27), niveau, plongee jusqu'au ruban vide, etape 2
      (24 cases de plus, mur de 102, liste 2,2,1,1,3,4,2,3,2,0 T0 c7), absorption des reliquats laisses par les deux
      plongees : la machine atteint
          const 0 <* 1^165 A> 0 1111 blocks [2; 2; 1; 1; 3; 4; 2; 1; 3; 2] 0 1^25 0^n r
      c'est-a-dire  retour_g (const 0 <* 1^165) 7 [2; 2; 1; 1; 3; 4; 2; 1; 3; 2] 6 n r  : un retour ordinaire de la
      famille PM (liste sans bloc vide, phi_PM), decalage 7, queue T6, sur un mur de 165 uns pose directement sur le ruban
      vide (la structure de l'etape 1 a ete mangee par la seconde plongee ; 48 cases gagnees a gauche : lo = -47).
      C'est la fleche F12 -> F18 de la carte, sans autre hypothese que les 220 zeros.
   Ce qui n'est pas dit : que la plongee suivante vers le ruban vide dispose bien de 220 zeros (le mur 1^165 grandit de 3
   par passage, il faut au moins 19 passages avant la plongee) ; et les fonds sur ruban vide atteints avec moins de 156
   zeros (jamais vus au banc). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule Plongee Niveau Fond Jonction JonctionMoule JonctionBalayee PM FermeturePM DefsK FermetureK PlongeeK FondReel FondReel2 FondReel3.

(* Un calcul fixe de k pas, par evaluation reflexive (TM.multistep_c, vm_compute). *)
Ltac calcul_fixe k := apply multistep_progress with (n := k); apply multistep_c_spec; vm_compute;
  repeat f_equal; try (rewrite <- const_unfold; reflexivity).

(* ---------- 1. Etape 1 de Phi : le mur de 101 sur le reliquat et la liste gelee [2; 2; 2] ---------- *)

(* Le mur d'origine que Phi construit, dans la forme de FondReel3 (B = const 0 <* 1^24, Ls = [2; 2; 2], n0 = 100). *)
Definition Wphi : side :=
  rstack [2; 2; 2] (const 0 <* [1]^^24 <* [0;0]) <* [1]^^6 <* [0] <* [1]^^100 <* [1].

Lemma Wphi_forme : Wphi = const 0 <* [1]^^24 <* [0;0] <* [1] <* [0;1;1]^^2 <* [1] <* [0;1;1]^^2 <* [1] <* [0;1;1]^^2
  <* [1]^^6 <* [0] <* [1]^^100 <* [1].
Proof. reflexivity. Qed.

(* 8798 pas, 156 zeros lus apres le 1 du front, aucune lecture au-dela. *)
Theorem phi1 n r :
  const 0 <{{A}} [1] *> [0]^^156 *> [0]^^n *> r -->+ retour_g Wphi 2 [1%nat; 4; O] O n r.
Proof. unfold retour_g, qz, Wphi. calcul_fixe 8797. Qed.

Lemma phi1_PM : PM [1%nat; 4; O] O.
Proof.
  unfold PM. apply (PS_intro [1%nat; 4] [O]).
  - apply nz_cons. split; [lia |]. apply nz_cons. split; [lia | constructor].
  - apply PR_sub, PS_nil.
  - intros _. discriminate.
Qed.

(* Le niveau que Phi demarre : un retour PM de decalage 2 sur Wphi, avec n zeros puis r. La famille est fermee
   (FermetureK.fermeture_pm_complete) : retour PM sur un mur de la grammaire posee sur Wphi, ou debut de plongee. *)
Corollary phi1_famille n r : 4 <= n ->
  exists W' K, MurK Wphi W' /\ retour_g Wphi 2 [1%nat; 4; O] O n r -->+ K /\
    ( (exists Ls' j' k', k' <= 4 /\ K = retour_g W' 2 Ls' j' (n - k') r /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof. intros Hn. apply fermeture_pm_complete; [right; right; reflexivity | apply phi1_PM | exact Hn]. Qed.

(* La forme du fond est dechargee pour ce niveau : tout debut de plongee de DebutComplet sur un mur de la grammaire
   posee sur Wphi traverse le mur, le reliquat 1^6 et la liste gelee [2; 2; 2], atteint le fond sur B = const 0 <* 1^24
   et sa jonction (FondReel3.fond_jonction_pm, hypotheses  nz [2; 2; 2]  et  3 <= 100  triviales). *)
Theorem phi1_fond_jonction W' c n R r : MurK Wphi W' -> DebutComplet c n R r ->
  exists qs r' K, r = [1;0;0] *> r' /\ W' <{{A}} r -->+ K /\ arrivee_pm (const 0 <* [1]^^24) 101 (debris qs *> r') K.
Proof.
  intros HM HD.
  apply (fond_jonction_pm W' [2; 2; 2] (const 0 <* [1]^^24) 100 c n R r); [| lia | exact HM | exact HD].
  repeat (apply nz_cons; split; [lia |]). constructor.
Qed.

(* ---------- 2. Phi complet : jusqu'au retour PM sur le mur de 165 pose sur le ruban vide ---------- *)

(* 41380 pas, 220 zeros lus apres le 1 du front, aucune lecture au-dela. *)
Theorem phi n r :
  const 0 <{{A}} [1] *> [0]^^220 *> [0]^^n *> r -->+
  retour_g (const 0 <* [1]^^165) 7 [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2] 6 n r.
Proof. unfold retour_g, qz. calcul_fixe 41379. Qed.

Lemma phi_PM : PM [2; 2; 1%nat; 1%nat; 3; 4; 2; 1%nat; 3; 2] 6.
Proof. unfold PM. apply PS_nz. repeat (apply nz_cons; split; [lia |]). constructor. Qed.

(* F12 -> F18 : depuis le fond sur ruban vide (220 zeros), la famille PM reprend sur le mur 1^165. *)
Corollary phi_famille n r : 4 <= n ->
  exists W' K, MurK (const 0 <* [1]^^165) W' /\
    const 0 <{{A}} [1] *> [0]^^220 *> [0]^^n *> r -->+ K /\
    ( (exists Ls' j' k', k' <= 4 /\ K = retour_g W' 7 Ls' j' (n - k') r /\ PM Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros Hn.
  destruct (fermeture_pm_complete (const 0 <* [1]^^165) 7 ltac:(right; left; reflexivity) _ 6 n r phi_PM Hn)
    as [W' [K [HW [HK Hres]]]].
  exists W', K. split; [exact HW |]. split; [| exact Hres].
  eapply progress_trans; [apply phi | exact HK].
Qed.
