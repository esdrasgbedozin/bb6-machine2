(* Machine 2 : la jonction du fond (etape 1). [Fond.fond_niveau] se termine sur
     B {{A}}> 0 1111 blocks Ls 0^n r
   un retour au mur dont la queue est vide (0 1^0) : aucun offset, [passage] ne s'applique pas.
   Resultat (traceur, puis preuve) : tout depend du dernier chiffre v de Ls.
   - v >= 2 : AUCUN pas de machine. Le dernier bloc 0 1^(3v) EST la queue 1^(6 + 3(v-2)) : la
     configuration est litteralement  retour_g B 6 (init Ls) (v - 2) n r  (lemme [jonction_v2]).
   - v = 1, Ls = P ++ [a; 1] avec P ++ [a] sans bloc vide : regle C avec m = 0 ([sweepC]), deux zeros
     consommes, resultat  blocks (P ++ [a+1]) 0^(n-2) r, soit  retour_g (B 111) 6 P (a-1) (n-2) r.
   - v = 1 avec un bloc vide dans Ls : regle B recursive ([coreB_v]) sur la sous-liste bump(X) ;
     si X est vide (Ls = P ++ [m+2; 0]) la marque et le bloc fusionnent en 1^7 ([fusion]) et le
     resultat est  blocks (P ++ [m]) 0 1^6 : retour_g (B 111) 6 (P ++ [m]) 0 (n-3) r.
   - Ls = [1] : la marque et le bloc fusionnent (1^7), puis la queue 1^7 ramene la tete en A sur le
     sommet du mur B 1111111 avec un 1 a droite : debut de plongee ([jonction_1]). Six zeros lus.
   La relation [vide] decrit le premier passage pour les cas v = 1 (et le cas v >= 2 vu comme un
   passage ordinaire par [core_g]) ; [vide_core] l'execute, [jonction] donne le retour au mur. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule Plongee Niveau Fond.

(* Decoupage d'une suite de zeros. *)
Lemma zeros_split m n (R : side) : m <= n -> [0]^^n *> R = [0]^^m *> [0]^^(n - m) *> R.
Proof.
  intros H. assert (E : n = m + (n - m)) by lia. rewrite E at 1. rewrite lpow_add, Str_app_assoc.
  reflexivity.
Qed.

(* ---------- Dernier chiffre >= 2 : reinterpretation, sans pas de machine ---------- *)

Lemma blocks_dernier P k n r : blocks (P ++ [S (S k)]) *> [0]^^n *> r = blocks P *> qz 6 k n r.
Proof.
  rewrite blocks_app_r, blocks_cons. unfold qz. cbn [blocks].
  replace (3 * S (S k)) with (6 + 3 * k) by lia. reflexivity.
Qed.

Theorem jonction_v2 B P k n r :
  B {{A}}> [0;1;1;1;1] *> blocks (P ++ [S (S k)]) *> [0]^^n *> r = retour_g B 6 P k n r.
Proof. unfold retour_g. rewrite blocks_dernier. reflexivity. Qed.

(* ---------- La fusion : marque 1 et bloc 1 avec queue vide ---------- *)

(* 15 pas ; seuls les deux zeros sont lus, r est quelconque. *)
Lemma fusion l r : l <* [0] {{A}}> [0;1;1;1;0;0] *> r -->* l <{{A}} [1]^^7 *> r.
Proof. execute. Qed.

(* ---------- Regle B avec queue vide (sous-liste non vide) ---------- *)
Lemma coreB_v V P (H : nz P) m b Y X' j' n n' R :
  (forall V', V' <* [0] {{A}}> blocks (S b :: Y) *> [0]^^n *> R -->*
              V' <{{A}} [1;1;1;1] *> blocks X' *> qz 6 j' n' R) ->
  V <* [0] {{A}}> blocks (P ++ S (S m) :: O :: b :: Y) *> [0]^^n *> R -->*
  V <{{A}} [1;1;1;1] *> blocks (P ++ m :: 1%nat :: X') *> qz 6 j' n' R.
Proof.
  intros Hsub. rewrite blocks_app_r, blocks_cons, blocks_cons, blocks_cons.
  replace (3 * S (S m)) with (S (3 * m + 5)) by lia.
  fol (rsList P H). replace (S (3 * m + 5)) with (3 * S (S m)) by lia.
  replace ([0] *> [1]^^(3 * S (S m)) *> [0] *> [1]^^(3 * 0) *> [0] *> [1]^^(3 * b) *> blocks Y *> [0]^^n *> R)
    with ([0] *> [1]^^(3 * S (S m)) *> [0;0] *> [1]^^(3 * b) *> blocks Y *> [0]^^n *> R) by reflexivity.
  fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [0; 1; 1] <* [1])
    with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1;1] <* [0] <* [1]) by reflexivity.
  replace ([1;1;1;1] *> [1]^^(3 * b) *> blocks Y *> [0]^^n *> R)
    with ([1;1] *> [1;1] *> [1]^^(3 * b) *> blocks Y *> [0]^^n *> R) by reflexivity.
  fol turn0.
  replace ([0;1] *> [1;1] *> [1]^^(3 * b) *> blocks Y *> [0]^^n *> R)
    with (blocks (S b :: Y) *> [0]^^n *> R)
    by (rewrite blocks_cons; replace (3 * S b) with (3 + 3 * b) by lia; rewrite lpow_add; reflexivity).
  replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1] <* [0; 1])
    with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1; 1] <* [0]) by reflexivity.
  fol Hsub.
  replace ([1;1;1;1] *> blocks X' *> qz 6 j' n' R) with ([1]^^(S 3) *> blocks X' *> qz 6 j' n' R) by reflexivity.
  fol (finale P H V m 3).
  rewrite blocks_app_r, blocks_cons, blocks_cons. fin.
Qed.

(* ---------- La relation du premier passage a queue vide ----------
   vide Ls Ls' j' : depuis  blocks Ls 0^n r  (n >= 4), le premier passage rend  blocks Ls' 0 1^(6+3j')
   suivi de n - k zeros (k <= 4) puis r : un retour au mur de decalage c = 6. *)
Inductive vide : list nat -> list nat -> nat -> Prop :=
  (* dernier chiffre >= 2 : passage ordinaire de (init Ls) avec la queue T(v-2), c = 6 *)
| vide_A : forall P k Ls' j', pas P k Ls' j' -> vide (P ++ [S (S k)]) Ls' j'
  (* dernier chiffre 1, precede de a >= 1 sans bloc vide : regle C (m = 0) *)
| vide_C : forall P a, nz P -> vide (P ++ [S a; 1%nat]) P a
  (* bloc vide final precede de m + 2 : fusion dans la sous-liste vide *)
| vide_B0 : forall P m, nz P -> vide (P ++ [S (S m); O]) (P ++ [m]) O
  (* bloc vide suivi d'une sous-liste non vide : regle B recursive *)
| vide_B : forall P m b Y X' j', nz P -> vide (S b :: Y) X' j' ->
    vide (P ++ S (S m) :: O :: b :: Y) (P ++ m :: 1%nat :: X') j'.

Theorem vide_core Ls Ls' j' : vide Ls Ls' j' -> forall n R, 4 <= n ->
  exists k, k <= 4 /\ forall V,
  V <* [0] {{A}}> blocks Ls *> [0]^^n *> R -->* V <{{A}} [1;1;1;1] *> blocks Ls' *> qz 6 j' (n - k) R.
Proof.
  intros Hv. induction Hv as [P k Ls' j' Hp | P a H | P m H | P m b Y X' j' H Hv IH]; intros n R Hn.
  - (* A : par core_g avec c = 6 *)
    destruct (core_g 6 ltac:(left; reflexivity) P k Ls' j' Hp n R Hn) as [k' [Hk Hc]].
    exists k'. split; [exact Hk |]. intros V. rewrite blocks_dernier. apply Hc.
  - (* C : sweepC avec m = 0, deux zeros consommes *)
    exists 2. split; [lia |]. intros V. rewrite blocks_app_r, !blocks_cons.
    replace ([0]^^n *> R) with ([0;0] *> [0]^^(n - 2) *> R)
      by (rewrite (zeros_split 2 n R); [reflexivity | lia]).
    replace ([0] *> [1]^^(3 * S a) *> [0] *> [1]^^(3 * 1) *> blocks [] *> [0;0] *> [0]^^(n - 2) *> R)
      with ([0] *> [1]^^(3 * S a) *> [0;1;1;1;0;0] *> [1]^^0 *> [0]^^(n - 2) *> R) by reflexivity.
    fol (sweepC V P H a 0). unfold qz. replace (3 * a + 6 + 0) with (6 + 3 * a) by lia. fin.
  - (* B0 : rsList, rsEnd, turn0, fusion, finale ; trois zeros consommes *)
    exists 3. split; [lia |]. intros V. rewrite blocks_app_r, !blocks_cons.
    replace ([0]^^n *> R) with ([0;0;0] *> [0]^^(n - 3) *> R)
      by (rewrite (zeros_split 3 n R); [reflexivity | lia]).
    replace (3 * S (S m)) with (S (3 * m + 5)) by lia.
    fol (rsList P H). replace (S (3 * m + 5)) with (3 * S (S m)) by lia.
    replace ([0] *> [1]^^(3 * S (S m)) *> [0] *> [1]^^(3 * 0) *> blocks [] *> [0;0;0] *> [0]^^(n - 3) *> R)
      with ([0] *> [1]^^(3 * S (S m)) *> [0;0] *> [0;0] *> [0]^^(n - 3) *> R) by reflexivity.
    fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
    replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [0; 1; 1] <* [1])
      with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1;1] <* [0] <* [1]) by reflexivity.
    replace ([1;1;1;1] *> [0;0] *> [0]^^(n - 3) *> R)
      with ([1;1] *> [1;1;0;0] *> [0]^^(n - 3) *> R) by reflexivity.
    fol turn0.
    replace ([0;1] *> [1;1;0;0] *> [0]^^(n - 3) *> R) with ([0;1;1;1;0;0] *> [0]^^(n - 3) *> R) by reflexivity.
    replace (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1] <* [0; 1])
      with (rstack P (V <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1; 1] <* [0]) by reflexivity.
    fol fusion.
    replace ([1]^^7 *> [0]^^(n - 3) *> R) with ([1]^^(S 3) *> [1;1;1] *> [0]^^(n - 3) *> R) by reflexivity.
    fol (finale P H V m 3). rewrite blocks_app_r, blocks_cons. unfold qz. fin.
  - (* B : recursion *)
    destruct (IH n R Hn) as [k [Hk Hs]]. exists k. split; [exact Hk |]. intros V.
    apply coreB_v; [exact H | exact Hs].
Qed.

Lemma vide_headok Ls Ls' j' : vide Ls Ls' j' -> headok Ls.
Proof.
  intros Hv. destruct Hv.
  - destruct P as [|x P]; cbn; [lia |]. apply (pas_headok _ _ _ _ H).
  - apply nz_app_headok; [assumption | lia].
  - apply nz_app_headok; [assumption | lia].
  - apply nz_app_headok; [assumption | lia].
Qed.

(* ---------- Le theoreme de jonction ----------
   Depuis la configuration finale de [fond_niveau] (queue vide, n >= 4 zeros puis r quelconque), le
   premier passage rend un retour au mur ordinaire de decalage c = 6, mur B 111, liste Ls', queue Tj',
   suivi de n - k zeros (k <= 4) puis r. *)
Theorem jonction B Ls Ls' j' n r : vide Ls Ls' j' -> 4 <= n ->
  exists k, k <= 4 /\
  B {{A}}> [0;1;1;1;1] *> blocks Ls *> [0]^^n *> r -->+ retour_g (B <* [1;1;1]) 6 Ls' j' (n - k) r.
Proof.
  intros Hv Hn. destruct (vide_core Ls Ls' j' Hv n r Hn) as [k [Hk Hc]].
  exists k. split; [exact Hk |].
  (* la marque : il faut 0 1 apres la marque, ce que donne headok Ls (premier bloc non vide) *)
  assert (E : exists r', blocks Ls *> [0]^^n *> r = [0;1] *> r').
  { destruct Ls as [|x Ls1].
    - exfalso. inversion Hv; destruct P; discriminate.
    - pose proof (vide_headok _ _ _ Hv) as Hh. cbn in Hh. destruct x as [|b]; [lia |].
      rewrite blocks_S. replace (3 * b + 3) with (S (3 * b + 2)) by lia. cbn [lpow].
      exists ([1]^^(3 * b + 2) *> blocks Ls1 *> [0]^^n *> r). reflexivity. }
  destruct E as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (B <* [0;0;1;1;1]) with (B <* [0;1;1;1] <* [0]) by reflexivity.
  fol (Hc (B <* [0;1;1;1])). rewrite retour_g_eq. fin.
Qed.

(* ---------- Ls = [1] : fusion puis plongee ---------- *)

(* La queue 1^7 (c = 7, j = 0) depuis la tete sur son 0 : [tailA7] avec j = 0. *)
Theorem jonction_1 B n r : 6 <= n ->
  B {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0]^^n *> r -->+
  B <* [1;1;1;1;1;1;1] <{{A}} [1] *> [1]^^7 *> [0]^^(n - 6) *> r.
Proof.
  intros Hn. cbn [blocks blk lpow].
  replace ([0]^^n *> r) with ([0;0] *> [0;0;0;0] *> [0]^^(n - 6) *> r)
    by (rewrite (zeros_split 6 n r); [reflexivity | lia]).
  eapply progress_evstep_trans; [apply markerP |].
  replace (B <* [0;0;1;1;1]) with (B <* [0;1;1;1] <* [0]) by reflexivity.
  replace ([0;1] *> [1;1] *> [0;0] *> [0;0;0;0] *> [0]^^(n - 6) *> r)
    with ([0;1;1;1;0;0] *> [0;0;0;0] *> [0]^^(n - 6) *> r) by reflexivity.
  fol fusion.
  replace (B <* [0;1;1;1] <{{A}} [1]^^7 *> [0;0;0;0] *> [0]^^(n - 6) *> r)
    with (B <* [1;1;1] {{A}}> [0] *> [1]^^(7 + 3 * 0) *> [0;0;0;0] *> [0]^^(n - 6) *> r) by reflexivity.
  fol (tailA7 0). fin.
Qed.

(* Debut de plongee sur le mur B 1^7 : la forme [plongee_depuis] de Niveau.v, mur B <* [1]^^6 <* [1]. *)
Corollary jonction_1_plongee B n r : 6 <= n ->
  exists r', B {{A}}> [0;1;1;1;1] *> blocks [1%nat] *> [0]^^n *> r -->+ B <* [1;1;1;1;1;1;1] <{{A}} [1] *> r'.
Proof. intros Hn. exists ([1]^^7 *> [0]^^(n - 6) *> r). apply jonction_1, Hn. Qed.

(* ---------- Existence d'un premier passage ---------- *)

(* Listes sans bloc vide : toute liste nz autre que [] et [1] a un premier passage. *)
Lemma vide_nz Ls : nz Ls -> Ls <> [] -> Ls <> [1%nat] -> exists Ls' j', vide Ls Ls' j'.
Proof.
  intros H Hne H1. destruct (exists_last Hne) as [P [v E]]. subst Ls.
  apply nz_last in H as [HP Hv].
  destruct v as [|[|k]]; [lia | |].
  - (* dernier chiffre 1 : P non vide, P = P' ++ [S a] *)
    assert (HPne : P <> []) by (intros E; subst; apply H1; reflexivity).
    destruct (exists_last HPne) as [P' [a E']]. subst P. apply nz_last in HP as [HP' Ha].
    destruct a as [|a]; [lia |]. exists P', a. rewrite <- app_assoc. apply vide_C, HP'.
  - (* dernier chiffre k + 2 : regle A sur P avec la queue T k *)
    exists (P ++ [k]), O. apply vide_A, pas_A, HP.
Qed.

(* Listes du moule : dernier chiffre v >= 2 avec init Ls dans le moule (sous-liste SM) et v <> 3. *)
Lemma vide_sm P k : SM k P -> k <> 1%nat -> exists Ls' j', vide (P ++ [S (S k)]) Ls' j'.
Proof.
  intros HS Hk. destruct (sm_pas k P HS Hk) as [Ls' [j' [Hp _]]]. exists Ls', j'. apply vide_A, Hp.
Qed.

(* ======================================================================================
   Etape 2 : les deux bouts de la jonction.
   (i) La queue T1 (dernier chiffre 3, hors du moule Moule qui exige j <> 1) : pour une liste sans
       bloc vide, un passage par la regle A ramene dans le moule ; pour la liste vide, [] T1 -> [1] T0
       -> [1; 0] T0 -> plongee ([fin_niveau_10_tous_g]).
   (ii) Totalite pour les listes sans bloc vide (Ls nz, non vide) : depuis la configuration finale de
       [fond_niveau], la machine atteint, en zero pas ou plus et sans s'arreter, un retour au mur de
       decalage 6 dans le moule, ou un debut de plongee. Budget : 16 zeros.
   Les budgets de zeros sont des majorants (chaque passage fini par la regle A en consomme 4, les
   autres 0 ; la fin de niveau [1; 0] en lit 4 ; la jonction de [1] en lit 6).
   ====================================================================================== *)

(* Une liste sans bloc vide est dans le moule des que j <> 1 et qu'elle n'est pas [1] avec T0. *)
Lemma Moule_nz P j : nz P -> j <> 1%nat -> ~ (P = [1%nat] /\ j = O) -> Moule P j.
Proof.
  intros HP Hj H1. split; [exact Hj |]. split; [exact H1 |]. left.
  rewrite <- (app_nil_r P). apply SM_intro; [exact HP | constructor | intros H; contradiction].
Qed.

(* La liste [1] avec T0 : un passage (regle A) donne [1; 0] T0, puis la fin de niveau [1; 0] : plongee
   sur le mur W 111. Huit zeros au plus sont consommes. *)
Lemma liste_1_plongee W n R : 8 <= n ->
  exists r', retour_g W 6 [1%nat] O n R -->+ W <* [1;1;1] <{{A}} [1] *> r'.
Proof.
  intros Hn.
  assert (Hp : pas [1%nat] O [1%nat; O] O) by (apply (pas_A [1%nat] O); repeat constructor).
  destruct (passage_g W 6 ltac:(left; reflexivity) [1%nat] O [1%nat; O] O n R Hp ltac:(lia)) as [k [Hk H1]].
  destruct (fin_niveau_10_tous_g (W <* [1;1;1]) 6 ltac:(left; reflexivity) (n - k) R ltac:(lia)) as [r' H2].
  exists r'. eapply progress_trans; [exact H1 | exact H2].
Qed.

(* La liste vide avec T1 (ce que donne la jonction pour Ls = [3]) : regle A, [1] T0, puis plongee sur le
   mur W 111 111. Douze zeros au plus. *)
Lemma vide_T1_plongee W n R : 12 <= n ->
  exists r', retour_g W 6 [] 1%nat n R -->+ W <* [1;1;1] <* [1;1;1] <{{A}} [1] *> r'.
Proof.
  intros Hn.
  assert (Hp : pas [] 1%nat [1%nat] O) by (apply (pas_A [] 1%nat); constructor).
  destruct (passage_g W 6 ltac:(left; reflexivity) [] 1%nat [1%nat] O n R Hp ltac:(lia)) as [k [Hk H1]].
  destruct (liste_1_plongee (W <* [1;1;1]) (n - k) R ltac:(lia)) as [r' H2].
  exists r'. eapply progress_trans; [exact H1 | exact H2].
Qed.

(* Liste sans bloc vide, non vide, avec T1 : un passage (regle A) ramene dans le moule. *)
Lemma nz_T1_moule W P n R : nz P -> P <> [] -> 4 <= n ->
  exists k, k <= 4 /\ retour_g W 6 P 1%nat n R -->+ retour_g (W <* [1;1;1]) 6 (P ++ [1%nat]) O (n - k) R
  /\ Moule (P ++ [1%nat]) O.
Proof.
  intros HP Hne Hn.
  destruct (passage_g W 6 ltac:(left; reflexivity) P 1%nat (P ++ [1%nat]) O n R (pas_A P 1%nat HP) Hn) as [k [Hk H1]].
  exists k. split; [exact Hk |]. split; [exact H1 |].
  apply Moule_nz.
  - apply nz_app. split; [exact HP |]. apply nz_cons. split; [lia | constructor].
  - lia.
  - intros [E _]. apply (f_equal (@length nat)) in E. rewrite length_app in E. cbn in E.
    destruct P; [apply Hne; reflexivity | cbn in E; lia].
Qed.

(* Ou arrive la jonction : un retour au mur de decalage 6 dans le moule (k <= b zeros consommes), ou un
   debut de plongee sur un certain mur (forme [plongee_depuis] de Niveau.v). *)
Definition arrivee (b n : nat) (R : side) (K : Q * tape) : Prop :=
  (exists W' Ls' j' k, k <= b /\ K = retour_g W' 6 Ls' j' (n - k) R /\ Moule Ls' j')
  \/ (exists W', plongee_depuis W' K).

Lemma arrivee_mono b b' n R K : b <= b' -> arrivee b n R K -> arrivee b' n R K.
Proof.
  intros Hb [[W' [Ls' [j' [k [Hk [E HM]]]]]] | H].
  - left. exists W', Ls', j', k. split; [lia | split; [exact E | exact HM]].
  - right. exact H.
Qed.

Lemma arrivee_shift b k1 n R K : arrivee b (n - k1) R K -> arrivee (b + k1) n R K.
Proof.
  intros [[W' [Ls' [j' [k [Hk [E HM]]]]]] | H].
  - left. exists W', Ls', j', (k + k1). split; [lia |]. split; [| exact HM].
    rewrite E. f_equal. lia.
  - right. exact H.
Qed.

(* (i) Queue T1 apres la jonction (dernier chiffre 3), liste sans bloc vide : moule ou plongee. *)
Theorem jonction_T1 W P n R : nz P -> 12 <= n ->
  exists K, retour_g W 6 P 1%nat n R -->+ K /\ arrivee 4 n R K.
Proof.
  intros HP Hn. destruct P as [|x P'].
  - destruct (vide_T1_plongee W n R Hn) as [r' H]. eexists. split; [exact H |].
    right. exists (W <* [1;1;1] <* [1;1;1]). exists r'. reflexivity.
  - destruct (nz_T1_moule W (x :: P') n R HP ltac:(discriminate) ltac:(lia)) as [k [Hk [H HM]]].
    eexists. split; [exact H |]. left. exists (W <* [1;1;1]), ((x :: P') ++ [1%nat]), O, k.
    split; [lia | split; [reflexivity | exact HM]].
Qed.

(* (ii) Totalite de la jonction pour les listes sans bloc vide. Le modele idealise du fond
   ([fond_niveau], debris rstack Ls) gele exactement ces listes : un chiffre 0 y serait un 1 isole,
   indistinguable du mur. Depuis la configuration finale de [fond_niveau], la machine atteint (en zero
   pas ou plus : pour un dernier chiffre >= 2 la configuration EST deja un retour au mur) un retour au
   mur dans le moule, ou un debut de plongee. Budget : 16 zeros (pire cas [2; 1] : regle C puis [] T1,
   [1] T0, [1; 0] T0, plongee). *)
Theorem jonction_totale_nz B Ls n r : nz Ls -> Ls <> [] -> 16 <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks Ls *> [0]^^n *> r -->* K /\ arrivee 8 n r K.
Proof.
  intros H Hne Hn. destruct (exists_last Hne) as [P [v E]]. subst Ls. apply nz_last in H as [HP Hv].
  destruct v as [|[|[|[|v']]]]; [lia | | | |].
  - (* dernier chiffre 1 *)
    destruct P as [|x P''].
    + (* Ls = [1] : fusion puis plongee *)
      destruct (jonction_1_plongee B n r ltac:(lia)) as [r' H1].
      eexists. split; [apply progress_evstep; exact H1 |].
      right. exists (B <* [1;1;1;1;1;1;1]). exists r'. reflexivity.
    + (* Ls = P' ++ [a + 1; 1] : regle C, resultat P' avec T a *)
      destruct (exists_last (l := x :: P'') ltac:(discriminate)) as [P' [a E']]. rewrite E' in *.
      apply nz_last in HP as [HP' Ha]. destruct a as [|a']; [lia |].
      assert (Hvd : vide ((P' ++ [S a']) ++ [1%nat]) P' a') by (rewrite <- app_assoc; apply vide_C, HP').
      destruct (jonction B _ P' a' n r Hvd ltac:(lia)) as [k [Hk H1]].
      destruct a' as [|[|a'']].
      * (* a' = 0 : P' avec T0 *)
        destruct (list_eq_dec Nat.eq_dec P' [1%nat]) as [EP | EP].
        { subst P'. destruct (liste_1_plongee (B <* [1;1;1]) (n - k) r ltac:(lia)) as [r' H2].
          eexists. split; [apply progress_evstep; eapply progress_trans; [exact H1 | exact H2] |].
          right. exists (B <* [1;1;1] <* [1;1;1]). exists r'. reflexivity. }
        { eexists. split; [apply progress_evstep; exact H1 |].
          left. exists (B <* [1;1;1]), P', O, k. split; [lia | split; [reflexivity |]].
          apply Moule_nz; [exact HP' | lia | intros [E2 _]; exact (EP E2)]. }
      * (* a' = 1 : queue T1 *)
        destruct (jonction_T1 (B <* [1;1;1]) P' (n - k) r HP' ltac:(lia)) as [K [H2 HK]].
        exists K. split; [apply progress_evstep; eapply progress_trans; [exact H1 | exact H2] |].
        apply (arrivee_mono (4 + k)); [lia |]. apply arrivee_shift. exact HK.
      * (* a' >= 2 : dans le moule *)
        eexists. split; [apply progress_evstep; exact H1 |].
        left. exists (B <* [1;1;1]), P', (S (S a'')), k. split; [lia | split; [reflexivity |]].
        apply Moule_nz; [exact HP' | lia | intros [_ E2]; discriminate].
  - (* dernier chiffre 2 : retour au mur de queue T0, sans pas de machine *)
    rewrite (jonction_v2 B P O n r).
    destruct (list_eq_dec Nat.eq_dec P [1%nat]) as [EP | EP].
    + subst P. destruct (liste_1_plongee B n r ltac:(lia)) as [r' H1].
      eexists. split; [apply progress_evstep; exact H1 |].
      right. exists (B <* [1;1;1]). exists r'. reflexivity.
    + eexists. split; [apply evstep_refl'; reflexivity |].
      left. exists B, P, O, O. split; [lia | split; [f_equal; lia |]].
      apply Moule_nz; [exact HP | lia | intros [E2 _]; exact (EP E2)].
  - (* dernier chiffre 3 : queue T1 *)
    rewrite (jonction_v2 B P 1%nat n r).
    destruct (jonction_T1 B P n r HP ltac:(lia)) as [K [H1 HK]].
    exists K. split; [apply progress_evstep; exact H1 |]. apply (arrivee_mono 4); [lia | exact HK].
  - (* dernier chiffre >= 4 : queue T(v - 2), j >= 2, dans le moule sans pas de machine *)
    rewrite (jonction_v2 B P (S (S v')) n r).
    eexists. split; [apply evstep_refl'; reflexivity |].
    left. exists B, P, (S (S v')), O. split; [lia | split; [f_equal; lia |]].
    apply Moule_nz; [exact HP | lia | intros [_ E2]; discriminate].
Qed.

(* Enchainement complet : depuis un debut de plongee sur un mur de n + 2 uns pose sur les debris
   0 0 rstack Ls (Ls sans bloc vide, non vide), la machine mange le mur, traverse les debris, et
   atteint un retour au mur dans le moule ou un nouveau debut de plongee. *)
Corollary fond_jonction Ls B n r : nz Ls -> Ls <> [] -> 16 <= n ->
  exists K, debut_plongee (rstack Ls (B <* [0;0])) (S n) r -->+ K /\ arrivee 8 n r K.
Proof.
  intros H Hne Hn. destruct (jonction_totale_nz B Ls n r H Hne Hn) as [K [HK Ha]].
  exists K. split; [| exact Ha]. eapply progress_evstep_trans; [apply fond_niveau | exact HK].
Qed.
