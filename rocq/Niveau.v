(* Machine 2 : le theoreme des niveaux.
   Depuis toute configuration au retour au mur dont la liste est dans le moule, la machine atteint,
   sans s'arreter, soit un nouveau retour au mur dont la liste est dans le moule (le mur a grandi :
   trois 1 de plus, ou la forme E2 "mur3"), soit un debut de plongee (tete en A sur le sommet du mur,
   un 1 a sa droite ; le mur reste a manger).
   Ce theoreme reunit [fermeture_listes] (combinatoire), [passage], [E1_E2] (la sortie E1 est
   poursuivie par le passage special E2 jusqu'a un retour au mur ordinaire), et les deux fins de niveau
   ([fin_niveau_bloc_vide], [fin_niveau_10_tous]).
   Il montre en particulier que les listes sans regle ne sont jamais atteintes au niveau superieur,
   a l'exception de [1; 0] avec T0 (produite seulement par E1 puis E2 depuis 1 0 1 1 T0), qui est
   couverte par un lemme de machine. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule E2 Plongee.

(* Le mur apres un niveau : trois 1 de plus (passage ordinaire), ou la forme E2 (E1 puis E2). *)
Definition mur_suivant (W W' : side) : Prop :=
  W' = W <* [1;1;1] \/ W' = mur3 (W <* [1;1;1]).

(* Debut de plongee sur le mur W' : tete en A sur le sommet de W', un 1 a sa droite.
   Si W' = W0 <* [1]^^n <* [1], c'est exactement [debut_plongee W0 n r]. *)
Definition plongee_depuis (W' : side) (k : Q * tape) : Prop :=
  exists r, k = W' <{{A}} [1] *> r.

Lemma plongee_depuis_debut W0 n r : plongee_depuis (W0 <* [1]^^n <* [1]) (debut_plongee W0 n r).
Proof. exists r. reflexivity. Qed.

(* Une sous-liste faible qui commence par un bloc vide est [0] ou 0 1 Z : ce qui suit le 0 est headok. *)
Lemma SM0_zero_headok j Y : SM0 j (O :: Y) -> headok Y.
Proof.
  intros [P [R [HP [HR E]]]]. destruct P as [|x P].
  - cbn in E. subst R. inversion HR; subst; cbn; auto.
  - cbn in E. injection E as E1 E2. subst. apply nz_cons in HP as [Hx _]. lia.
Qed.

(* Apres un retour au mur W' dont la liste est le resultat brut d'un passage (SM0, queue <> 1,
   conditions de tete) : la liste est dans le moule, ou bien la machine atteint un debut de plongee. *)
(* Avec contexte droit explicite (aucun zero lu par la fin de niveau par bloc vide). *)
Lemma suite_retour_g W' c (Hc : offset c) Z' j' n R : SM0 j' Z' -> j' <> 1%nat -> TopOk Z' j' ->
  Moule Z' j' \/ exists r, retour_g W' c Z' j' n R -->+ W' <{{A}} [1] *> r.
Proof.
  intros HS0 Hj' HT. destruct (sm0_moule j' Z' HS0 Hj' HT) as [HM | [Y EY]].
  - left. exact HM.
  - right. subst Z'.
    destruct (fin_niveau_bloc_vide_g W' c Hc Y j' n R (SM0_zero_headok j' Y HS0)) as [R' [_ Hr]].
    exists ([0;0;1;1;1;1;1] *> R').
    replace ([1] *> [0;0;1;1;1;1;1] *> R') with ([1;0;0;1;1;1;1] *> [1] *> R') by reflexivity.
    exact Hr.
Qed.

Lemma suite_retour W' c (Hc : offset c) Z' j' : SM0 j' Z' -> j' <> 1%nat -> TopOk Z' j' ->
  Moule Z' j' \/ exists r, retour W' c Z' j' -->+ W' <{{A}} [1] *> r.
Proof.
  intros HS0 Hj' HT. destruct (suite_retour_g W' c Hc Z' j' 4 (const 0) HS0 Hj' HT) as [HM | [r Hr]].
  - left. exact HM.
  - right. exists r. rewrite retour_g_const_any in Hr. exact Hr.
Qed.

(* Le theoreme des niveaux avec contexte droit explicite : n >= 8 zeros apres la queue (deux passages
   au plus : E1 puis E2, ou un passage puis la fin de niveau [1; 0]), k <= 8 consommes. *)
Theorem niveau_g W c (Hc : offset c) Ls j n R : Moule Ls j -> 8 <= n ->
  exists k W' K, k <= 8 /\ mur_suivant W W' /\ retour_g W c Ls j n R -->+ K /\
    ( (exists Ls' j', K = retour_g W' c Ls' j' (n - k) R /\ Moule Ls' j')
    \/ plongee_depuis W' K ).
Proof.
  intros [Hj [H1 HS]] Hn. destruct HS as [HS | [Z [HZ EZ]]].
  - (* Sous-liste du moule : passage ordinaire, le mur gagne trois 1. *)
    destruct (sm_pas j Ls HS Hj) as [Ls' [j' [Hp [Hj' [HS0 Htop]]]]].
    destruct Htop as [Hexc | HT]; [exfalso; apply H1; exact Hexc |].
    destruct (passage_g W c Hc Ls j Ls' j' n R Hp ltac:(lia)) as [k [Hk Hpass]].
    exists k, (W <* [1;1;1]).
    destruct (suite_retour_g (W <* [1;1;1]) c Hc Ls' j' (n - k) R HS0 Hj' HT) as [HM' | [r Hr]].
    + exists (retour_g (W <* [1;1;1]) c Ls' j' (n - k) R). split; [lia |]. split; [left; reflexivity |]. split.
      * exact Hpass.
      * left. exists Ls', j'. auto.
    + exists (W <* [1;1;1] <{{A}} [1] *> r). split; [lia |]. split; [left; reflexivity |]. split.
      * eapply progress_trans; [exact Hpass | exact Hr].
      * right. exists r. reflexivity.
  - (* Forme E1 : 1 0 1 Z. E1 puis le passage special E2 ramenent au retour au mur mur3. *)
    subst Ls.
    assert (Hdec : (Z = [1%nat] /\ j = O) \/ ~ (Z = [1%nat] /\ j = O)).
    { destruct (list_eq_dec Nat.eq_dec Z [1%nat]); destruct (Nat.eq_dec j O); tauto. }
    destruct Hdec as [[EZ1 Ej] | Hne].
    + (* L'exception : Z = [1], T0. E2 produit la liste 1 0 sans regle, fin de niveau. *)
      subst Z j.
      assert (Hp : pas [1%nat] O [1%nat; O] O) by (apply (pas_A [1%nat] O); repeat constructor).
      destruct (E1_E2_g W c Hc [1%nat] O [1%nat; O] O n R Hp ltac:(lia)) as [k [Hk He]].
      destruct (fin_niveau_10_tous_g (mur3 (W <* [1;1;1])) c Hc (n - k) R ltac:(lia)) as [r Hr].
      exists k, (mur3 (W <* [1;1;1])), (mur3 (W <* [1;1;1]) <{{A}} [1] *> r).
      split; [lia |]. split; [right; reflexivity |]. split.
      * eapply progress_trans; [exact He | exact Hr].
      * right. exists r. reflexivity.
    + (* Cas general : le sous-passage de Z satisfait les conditions de tete. *)
      destruct (sm_pas j Z HZ Hj) as [Z' [j' [Hp [Hj' [HS0 Htop]]]]].
      destruct Htop as [Hexc | HT]; [exfalso; apply Hne; exact Hexc |].
      destruct (E1_E2_g W c Hc Z j Z' j' n R Hp ltac:(lia)) as [k [Hk He]].
      exists k, (mur3 (W <* [1;1;1])).
      destruct (suite_retour_g (mur3 (W <* [1;1;1])) c Hc Z' j' (n - k) R HS0 Hj' HT) as [HM' | [r Hr]].
      * exists (retour_g (mur3 (W <* [1;1;1])) c Z' j' (n - k) R). split; [lia |]. split; [right; reflexivity |]. split.
        { exact He. }
        { left. exists Z', j'. auto. }
      * exists (mur3 (W <* [1;1;1]) <{{A}} [1] *> r). split; [lia |]. split; [right; reflexivity |]. split.
        { eapply progress_trans; [exact He | exact Hr]. }
        { right. exists r. reflexivity. }
Qed.

(* Le theoreme des niveaux, cas const 0 (enonce d'origine). *)
Theorem niveau W c (Hc : offset c) Ls j : Moule Ls j ->
  exists W' k, mur_suivant W W' /\ retour W c Ls j -->+ k /\
    ( (exists Ls' j', k = retour W' c Ls' j' /\ Moule Ls' j')
    \/ plongee_depuis W' k ).
Proof.
  intros HM. destruct (niveau_g W c Hc Ls j 8 (const 0) HM (le_n 8)) as [k [W' [K [_ [Hmur [HK Hres]]]]]].
  rewrite retour_g_const_any in HK. exists W', K. split; [exact Hmur |]. split; [exact HK |].
  destruct Hres as [[Ls' [j' [E HM']]] | Hpl].
  - left. exists Ls', j'. rewrite retour_g_const_any in E. auto.
  - right. exact Hpl.
Qed.

(* Corollaire : les listes sans regle hors du moule ne sont jamais atteintes au niveau superieur.
   Toute sortie du niveau est un retour dans le moule ou un debut de plongee. Le cas r = 0. *)
Corollary niveau_r0 W Ls j : Moule Ls j ->
  exists W' k, mur_suivant W W' /\ retour W 6 Ls j -->+ k /\
    ( (exists Ls' j', k = retour W' 6 Ls' j' /\ Moule Ls' j')
    \/ plongee_depuis W' k ).
Proof. apply niveau. left. reflexivity. Qed.
