(* Machine 2 : le fond reel avec reliquat (carte F6) et sa jonction (carte F5), 10 decembre 2026, troisieme seance.

   Ce que le banc bb6/fond/ montre sous le mur d'origine (analyse-long-p2-p6.txt, lignes "SOUS LE MUR") :
   le mur d'origine W = 1^(n0+1) est pose soit directement sur la liste gelee  rstack Ls (B 0 0)  (modele de
   Fond.fond_niveau), soit sur un reliquat  1^6 0  lui-meme pose sur la liste gelee :
       B 0 0 | rstack Ls | 1^6 0 | 1^(n0+1) | pieces de la grammaire MurK | ... tete ...
   (premier fond : B = 1^24, Ls = [2; 2; 2], tape  1^24 0 0 111 0 11 0 111 0 11 0 111 0 11 0 1^6 0 1^125 ...).
   Le reliquat n'est pas un chiffre gele : c'est  1^6  colle au 0 final de la liste gelee, puis un 0.

   1. Traversee du reliquat (relique_traversee) : apres le mur (Regles.eat), le front  1 0 0  arrive sur le 0 qui
      separe le mur du reliquat ; Regles.bounce le retourne (<A 1111), Regles.sweepL mange les six 1 : la tete
      arrive en A sur le sommet de ce qui est sous le reliquat avec  1111 0 0 0 0 111  a sa droite, puis les zeros du
      mur. Puis Regles.cstack_sweep (la liste gelee nz est  cstack Ls (B 0) 0) rend le compteur de remontee
          B {{A}}> 0 1111 blocks (Ls ++ [0; 0; 0; 1]) 0^(n0+1) r        (fond_relique).
      Le reliquat est lu comme les chiffres  0 0 0 1  ajoutes a la liste gelee (comme Collision6 lit le reliquat F7
      comme des chiffres). Queue vide, comme dans Fond.fond_niveau.
   2. Jonction de ce compteur (jonction_relique), selon le dernier chiffre v de Ls :
      - v >= 2 (Ls = P ++ [m+2]) : regle B sur le bloc vide, fusion de la marque (Jonction.fusion) : le resultat est
        le retour ordinaire  retour_g (B 111) 6 (P ++ [m]) 1 n r  (queue T1, aucun zero consomme) ;
      - v = 1, P non vide (Ls = P' ++ [a+1; 1]) : le bloc 1 et la marque font  1^7, balayage vers B : le compteur
        B 111 {{A}}> 0 1111 blocks (P' ++ [a+2; 0; 1]) 0^n r, puis Jonction.jonction (relation vide, regle B puis
        regle A sur [2]) : retour_g (B 111 111) 6 (P' ++ [a; 1; 0]) 0 (n-k) r, k <= 4 ;
      - Ls = [1] : le compteur  B 111 {{A}}> 0 1^7 0 0 111 0^n r  (marque 2, DefsK.pont_k), puis la queue 1^7
        ramene la tete sur le sommet de  B 1^7  : debut de plongee dans B (sous-liste vide : Phi si B est le mur
        de 24) ;
      - Ls = [] : liste [0; 0; 0; 1] a bloc vide en tete : debut de plongee dans B (JonctionMoule.fond_tete_vide).
      Les retours obtenus sont dans PS0 : la fermeture FermetureK.fermeture_k / FermeturePM.sortie_ps0 prend le
      relais (retour PM sur un mur de la grammaire, ou debut de plongee).
   3. Enchainement (fond_jonction_relique, fond_jonction_relique_complet, fond_jonction_pm) : depuis un debut de
      plongee de DebutComplet sur un mur de la grammaire pose sur le mur d'origine, a travers le mur, le reliquat, la
      liste gelee et la jonction : retour ordinaire de liste dans PM sur un mur de la grammaire posee sur B, ou debut
      de plongee sur un tel mur, ou (Ls = [1]) debut de plongee sur B 1^7.
      Le cas du mur pose directement sur la liste gelee est Fond.fond_niveau puis JonctionBalayee.fond_jonction_gelee2
      (listes gelee2) : fond_jonction_direct_complet le reenonce depuis DebutComplet et la grammaire.
   Hypotheses honnetes : la forme du fond (reliquat 1^6 puis rstack Ls (B 0 0), Ls sans chiffre 0) est celle que
   le banc montre, elle n'est pas deduite ; le fond sur ruban vide (Phi, F12) n'est pas traite. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List Arith Lia.
Import ListNotations.
From Machine2 Require Import Defs Regles Moule Plongee Niveau Fond Jonction JonctionMoule JonctionBalayee PM FermeturePM DefsK FermetureK PlongeeK FondReel FondReel2.

(* ---------- 1. Traversee du reliquat ---------- *)

(* Regles.bounce avec progres. *)
Lemma bounceP l r : l <* [0] <{{A}} [1;0;0] *> r -->+ l <{{A}} [1;1;1;1] *> r.
Proof. execute. Qed.

(* Depuis un debut de plongee (front 1 0 0) sur le mur  1^(n0+1)  pose sur le reliquat  0 1^6 0  (le premier 0 est
   le sommet de l) : la tete arrive en A sur le sommet de l avec  1111 0 0 0 0 111  puis les n0 + 1 zeros du mur. *)
Theorem relique_traversee l n0 r :
  l <* [0] <* [1]^^6 <* [0] <* [1]^^n0 <* [1] <{{A}} [1;0;0] *> r -->+
  l <{{A}} [1;1;1;1] *> [0;0;0;0;1;1;1] *> [0]^^(S n0) *> r.
Proof.
  eapply evstep_progress_trans.
  - apply (eat n0 (l <* [0] <* [1]^^6 <* [0]) ([0;0] *> r)).
  - replace ([1] *> [0]^^(S n0) *> [0;0] *> r) with ([1;0;0] *> [0]^^(S n0) *> r)
      by (cbn [lpow]; repeat rewrite Str_app_assoc; cbn; repeat rewrite sh0; reflexivity).
    eapply progress_evstep_trans; [apply bounceP |].
    replace (l <* [0] <* [1]^^6) with (l <* [0] <* [1]^^(S 4) <* [1]) by reflexivity.
    replace ([1;1;1;1] *> [0]^^(S n0) *> r) with ([1]^^(S 3) *> [0]^^(S n0) *> r) by reflexivity.
    fol (sweepL 4 3). fin.
Qed.

(* Le fond reel avec reliquat : la liste gelee  rstack Ls (B 0 0)  (Ls sans chiffre 0), le reliquat  1^6 0, le mur
   1^(n0+1) ; depuis un debut de plongee sur ce mur, le compteur de remontee de liste  Ls ++ [0; 0; 0; 1], queue vide,
   n0 + 1 zeros, puis r. *)
Theorem fond_relique Ls (H : nz Ls) B n0 r :
  rstack Ls (B <* [0;0]) <* [1]^^6 <* [0] <* [1]^^n0 <* [1] <{{A}} [1;0;0] *> r -->+
  B {{A}}> [0;1;1;1;1] *> blocks (Ls ++ [O;O;O;1%nat]) *> [0]^^(S n0) *> r.
Proof.
  replace (B <* [0;0]) with (B <* [0] <* [0]) by reflexivity.
  rewrite (rstack_cstack Ls H).
  eapply progress_evstep_trans; [apply (relique_traversee (cstack Ls (B <* [0])) n0 r) |].
  fol (cstack_sweep Ls H). rewrite blocks_app_r. fin.
Qed.

(* ---------- 2. La jonction du compteur  Ls ++ [0; 0; 0; 1]  a queue vide ---------- *)

Lemma blocks_relique Ls X : blocks (Ls ++ [O;O;O;1%nat]) *> X = blocks Ls *> [0;0;0;0;1;1;1] *> X.
Proof. rewrite blocks_app_r. reflexivity. Qed.

Lemma blocks_last P x X : blocks (P ++ [x]) *> X = blocks P *> [0] *> [1]^^(3 * x) *> X.
Proof. rewrite blocks_app_r, blocks_cons. reflexivity. Qed.

(* Dernier chiffre >= 2 : Ls = P ++ [m + 2]. Marque, balayage de P, demi-tour sur le bloc vide (rsEnd, turn0),
   fusion de la marque et du bloc vide avec les trois 1 du reliquat (1^10), balayage retour (finale) : retour
   ordinaire de liste P ++ [m], queue T1, mur B 111, aucun zero consomme. *)
Theorem jonction_relique_v2 B P (HP : nz P) m n r :
  B {{A}}> [0;1;1;1;1] *> blocks (P ++ [S (S m); O; O; O; 1%nat]) *> [0]^^n *> r -->+
  retour_g (B <* [1;1;1]) 6 (P ++ [m]) 1 n r.
Proof.
  replace (P ++ [S (S m); O; O; O; 1%nat]) with ((P ++ [S (S m)]) ++ [O; O; O; 1%nat])
    by (rewrite <- app_assoc; reflexivity).
  rewrite blocks_relique, blocks_last.
  replace (3 * S (S m)) with (S (3 * m + 5)) by lia.
  destruct (shape P (3 * m + 5) ([0;0;0;0;1;1;1] *> [0]^^n *> r) (nz_headok P HP)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (B <* [0;0;1;1;1]) with (B <* [0;1;1;1] <* [0]) by reflexivity.
  fol (rsList P HP). replace (S (3 * m + 5)) with (3 * S (S m)) by lia.
  replace ([0;0;0;0;1;1;1] *> [0]^^n *> r) with ([0;0] *> [0;0;1;1;1] *> [0]^^n *> r) by reflexivity.
  fol rsEnd. cbn [lpow]. rewrite Str_app_assoc.
  replace (rstack P (B <* [0;1;1;1] <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [0; 1; 1] <* [1])
    with (rstack P (B <* [0;1;1;1] <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1;1] <* [0] <* [1]) by reflexivity.
  replace ([1;1;1;1] *> [0;0;1;1;1] *> [0]^^n *> r) with ([1;1] *> [1;1;0;0;1;1;1] *> [0]^^n *> r) by reflexivity.
  fol turn0.
  replace ([0;1] *> [1;1;0;0;1;1;1] *> [0]^^n *> r) with ([0;1;1;1;0;0] *> [1;1;1] *> [0]^^n *> r) by reflexivity.
  replace (rstack P (B <* [0;1;1;1] <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1] <* [0; 1])
    with (rstack P (B <* [0;1;1;1] <* [0]) <* [1] <* [0; 1; 1] ^^ m <* [1; 1; 1] <* [0]) by reflexivity.
  fol fusion.
  replace ([1]^^7 *> [1;1;1] *> [0]^^n *> r) with ([1]^^(S 9) *> [0]^^n *> r) by reflexivity.
  fol (finale P HP (B <* [0;1;1;1]) m 9). unfold retour_g, qz. rewrite blocks_app_r, blocks_cons. fin.
Qed.

(* Dernier chiffre 1 : Ls = P ++ [1]. Marque, balayage de P, demi-tour sur le bloc 1 (rsEnd avec k = 0) : la pile est
   cstack P (B 0111) 0 11 ; sweepL puis cstack_sweep : la tete revient sur B 111 avec  0 1111 blocks P 111 0 0 111
   a droite (le bloc 1 et la marque ont fusionne, le dernier chiffre de P a grandi de 1). Vrai aussi pour P = []. *)
Theorem jonction_relique_v1_brut B P (HP : nz P) n r :
  B {{A}}> [0;1;1;1;1] *> blocks (P ++ [1%nat; O; O; O; 1%nat]) *> [0]^^n *> r -->+
  B <* [1;1;1] {{A}}> [0;1;1;1;1] *> blocks P *> [1;1;1] *> [0;0;1;1;1] *> [0]^^n *> r.
Proof.
  replace (P ++ [1%nat; O; O; O; 1%nat]) with ((P ++ [1%nat]) ++ [O; O; O; 1%nat])
    by (rewrite <- app_assoc; reflexivity).
  rewrite blocks_relique, blocks_last.
  replace ([0] *> [1]^^(3 * 1) *> [0;0;0;0;1;1;1] *> [0]^^n *> r)
    with ([0] *> [1]^^(S 2) *> [0;0;0;0;1;1;1] *> [0]^^n *> r) by reflexivity.
  destruct (shape P 2 ([0;0;0;0;1;1;1] *> [0]^^n *> r) (nz_headok P HP)) as [r' E]. rewrite E.
  eapply progress_evstep_trans; [apply markerP |]. rewrite <- E.
  replace (B <* [0;0;1;1;1]) with (B <* [0;1;1;1] <* [0]) by reflexivity.
  fol (rsList P HP).
  replace ([0] *> [1]^^(S 2) *> [0;0;0;0;1;1;1] *> [0]^^n *> r)
    with ([0] *> [1]^^(3 * S 0) *> [0;0] *> [0;0;1;1;1] *> [0]^^n *> r) by reflexivity.
  fol rsEnd. cbn [lpow].
  rewrite (rstack_cstack P HP).
  replace (cstack P (B <* [0;1;1;1]) <* [0] <* [1] <* [] <* [1])
    with (cstack P (B <* [0;1;1;1]) <* [0] <* [1]^^(S 0) <* [1]) by reflexivity.
  replace ([1;1;1;1] *> [0;0;1;1;1] *> [0]^^n *> r) with ([1]^^(S 3) *> [0;0;1;1;1] *> [0]^^n *> r) by reflexivity.
  fol (sweepL 0 3). fol (cstack_sweep P HP). fin.
Qed.

(* Mise en forme de liste : P = P' ++ [a], le bloc a a grandi de 1 et  0 0 111  est  blocks [0; 1]. *)
Lemma blocks_grandi P' a X :
  blocks (P' ++ [a]) *> [1;1;1] *> [0;0;1;1;1] *> X = blocks (P' ++ [S a; O; 1%nat]) *> X.
Proof.
  rewrite blocks_last.
  replace (P' ++ [S a; O; 1%nat]) with ((P' ++ [S a]) ++ [O; 1%nat]) by (rewrite <- app_assoc; reflexivity).
  rewrite blocks_app_r, blocks_last.
  replace (3 * S a) with (3 * a + 3) by lia. rewrite lpow_add, Str_app_assoc. reflexivity.
Qed.

(* Dernier chiffre 1, P = P' ++ [a + 1] non vide : le compteur  B 111 {{A}}> 0 1111 blocks (P' ++ [a + 2; 0; 1]) 0^n r,
   puis la jonction (Jonction.jonction) : regle B sur le bloc vide, sous-liste [2], regle A : retour ordinaire
   retour_g (B 111 111) 6 (P' ++ [a; 1; 0]) 0 (n - k) r, k <= 4. *)
Lemma vide_relique P' a : nz P' -> vide (P' ++ [S (S a); O; 1%nat]) (P' ++ [a; 1%nat; O]) O.
Proof.
  intros HP'.
  change (P' ++ [S (S a); O; 1%nat]) with (P' ++ S (S a) :: O :: 1%nat :: []).
  change (P' ++ [a; 1%nat; O]) with (P' ++ a :: 1%nat :: [O]).
  apply vide_B; [exact HP' |].
  change (vide ([] ++ [S (S O)]) ([] ++ [O]) O). apply vide_A. apply pas_A. constructor.
Qed.

Theorem jonction_relique_v1 B P' a (HP' : nz P') n r : 4 <= n ->
  exists k, k <= 4 /\
  B {{A}}> [0;1;1;1;1] *> blocks ((P' ++ [S a]) ++ [1%nat; O; O; O; 1%nat]) *> [0]^^n *> r -->+
  retour_g (B <* [1;1;1] <* [1;1;1]) 6 (P' ++ [a; 1%nat; O]) O (n - k) r.
Proof.
  intros Hn.
  assert (HP : nz (P' ++ [S a])) by (apply nz_app; split; [exact HP' | apply nz_cons; split; [lia | constructor]]).
  destruct (jonction (B <* [1;1;1]) (P' ++ [S (S a); O; 1%nat]) (P' ++ [a; 1%nat; O]) O n r (vide_relique P' a HP') Hn)
    as [k [Hk H2]].
  exists k. split; [exact Hk |].
  eapply progress_trans; [apply (jonction_relique_v1_brut B (P' ++ [S a]) HP n r) |].
  rewrite blocks_grandi. exact H2.
Qed.

(* Ls = [1] : le compteur  B 111 {{A}}> 0 1^7 0 0 111 0^n r  (marque 2) ; le pont (DefsK.pont_k, m = 0) absorbe la
   marque et le bloc vide ; la queue  1^7  (Regles.tailA7 avec j = 0) ramene la tete en A sur le sommet de
   B 1^7 = mur_pont 0 (B 111) 1111 ... : debut de plongee dans B. Quatre zeros lus. *)
Theorem jonction_relique_1 B n r : 4 <= n ->
  B {{A}}> [0;1;1;1;1] *> blocks [1%nat; O; O; O; 1%nat] *> [0]^^n *> r -->+
  B <* [1]^^6 <* [1] <{{A}} [1] *> [1;1;1;0;0] *> [1]^^7 *> [0]^^(n - 4) *> r.
Proof.
  intros Hn.
  eapply progress_trans; [apply (jonction_relique_v1_brut B [] (Forall_nil _) n r) |].
  replace ([0;1;1;1;1] *> blocks [] *> [1;1;1] *> [0;0;1;1;1] *> [0]^^n *> r)
    with ([0] *> [1]^^(3 * S (S 0) + 1) *> [0;0] *> [1;1;1] *> [0]^^n *> r) by reflexivity.
  eapply progress_evstep_trans; [apply pont_k |].
  replace ([0]^^n *> r) with ([0;0;0;0] *> [0]^^(n - 4) *> r)
    by (rewrite (zeros_split 4 n r); [reflexivity | lia]).
  replace ([0;1;1;1;1] *> [1;1;1] *> [0;0;0;0] *> [0]^^(n - 4) *> r)
    with ([0] *> [1]^^(7 + 3 * 0) *> [0;0;0;0] *> [0]^^(n - 4) *> r) by reflexivity.
  fol (tailA7 0). cbn [lpow]. unfold mur_pont. cbn [lpow].
  replace (B <* [1; 1; 1] <* [1] <* [] <* [0; 1; 1; 1] <* [1] <* [] <* [1; 1; 1])
    with (B <* [1]^^6 <* [1] <* [0] <* [1]^^(S 2) <* [1]) by reflexivity.
  replace ([1]^^(S 7) *> [0]^^(n - 4) *> r) with ([1]^^(S 7) *> [0]^^(n - 4) *> r) by reflexivity.
  fol (sweepL 2 7). fin.
Qed.

(* ---------- Les listes obtenues sont dans PS0 ---------- *)

Lemma PS0_app0 P : nz P -> PS0 (P ++ [O]).
Proof.
  intros HP. destruct P as [|p P0].
  - right. exists (@nil nat). split; [exact PS_nil | reflexivity].
  - left. apply (PS_intro (p :: P0) [O] HP (PR_sub [] PS_nil)). intros _. discriminate.
Qed.

Lemma PS0_app_m P m : nz P -> PS0 (P ++ [m]).
Proof.
  intros HP. destruct m as [|m'].
  - apply PS0_app0, HP.
  - left. apply PS_nz. apply nz_app. split; [exact HP | apply nz_cons; split; [lia | constructor]].
Qed.

Lemma PS0_m10 P' m : nz P' -> PS0 (P' ++ [m; 1%nat; O]).
Proof.
  intros HP'. destruct m as [|m'].
  - destruct P' as [|p P0].
    + right. exists [1%nat; O]. split; [| reflexivity].
      apply (PS_intro [1%nat] [O]); [apply nz_cons; split; [lia | constructor] | apply PR_sub, PS_nil | intros _; discriminate].
    + left. apply (PS_intro (p :: P0) (O :: [1%nat; O]) HP'); [| intros _; discriminate].
      apply PR_sub. apply (PS_intro [1%nat] [O]); [apply nz_cons; split; [lia | constructor] | apply PR_sub, PS_nil | intros _; discriminate].
  - left. replace (P' ++ [S m'; 1%nat; O]) with ((P' ++ [S m'; 1%nat]) ++ [O]) by (rewrite <- app_assoc; reflexivity).
    apply PS_intro; [| apply PR_sub, PS_nil | intros _; destruct P'; discriminate].
    apply nz_app. split; [exact HP' |]. apply nz_cons. split; [lia |]. apply nz_cons. split; [lia | constructor].
Qed.

(* ---------- La jonction du fond reel avec reliquat ---------- *)

(* Ou arrive la jonction : FermetureK.sortie_k B 6 n r K (retour ordinaire de decalage 6, liste PS0, sur un mur de la
   grammaire posee sur B, k <= 4 zeros consommes ; ou debut de plongee sur un tel mur), ou, pour Ls = [1] seulement,
   un debut de plongee sur B 1^7 (sous-liste vide : le fond suivant est ce qui est sous B). *)
Definition sortie_relique (B : side) (n : nat) (r : side) (K : Q * tape) : Prop :=
  sortie_k B 6 n r K \/ plongee_depuis (B <* [1]^^6 <* [1]) K.

Theorem jonction_relique B Ls n r : nz Ls -> 4 <= n ->
  exists K, B {{A}}> [0;1;1;1;1] *> blocks (Ls ++ [O;O;O;1%nat]) *> [0]^^n *> r -->+ K /\ sortie_relique B n r K.
Proof.
  intros H Hn. destruct Ls as [|x Ls0].
  - (* Ls = [] : liste [0; 0; 0; 1] a bloc vide en tete : plongee dans B *)
    replace ([0]^^n *> r) with (0 >> ([0]^^(n - 1) *> r)) by (rewrite (zeros_split 1 n r); [reflexivity | lia]).
    destruct (fond_tete_vide B [O; O; 1%nat] ([0]^^(n - 1) *> r)) as [K [HK Hpl]].
    exists K. split; [exact HK |]. left. right. exists B. split; [apply MurK_refl | exact Hpl].
  - assert (Hne : x :: Ls0 <> []) by discriminate.
    destruct (exists_last Hne) as [P [v E]]. rewrite E in *. clear Hne E. apply nz_last in H as [HP Hv].
    destruct v as [|[|m]]; [lia | |].
    + (* dernier chiffre 1 *)
      destruct P as [|p P0].
      * (* Ls = [1] *)
        eexists. split; [apply (jonction_relique_1 B n r Hn) |]. right. eexists. reflexivity.
      * assert (HPne : p :: P0 <> []) by discriminate.
        destruct (exists_last HPne) as [P' [a E']]. rewrite E' in *. clear HPne E'. apply nz_last in HP as [HP' Ha].
        destruct a as [|a]; [lia |].
        destruct (jonction_relique_v1 B P' a HP' n r Hn) as [k [Hk H1]].
        eexists. split.
        { replace (((P' ++ [S a]) ++ [1%nat]) ++ [O; O; O; 1%nat]) with ((P' ++ [S a]) ++ [1%nat; O; O; O; 1%nat])
            by (rewrite <- (app_assoc (P' ++ [S a]) [1%nat] [O; O; O; 1%nat]); reflexivity). exact H1. }
        left. left. exists (B <* [1;1;1] <* [1;1;1]), (P' ++ [a; 1%nat; O]), O, k.
        split; [apply MurK_111, MurK_111, MurK_refl |]. split; [exact Hk |]. split; [reflexivity | apply PS0_m10, HP'].
    + (* dernier chiffre m + 2 *)
      eexists. split.
      { replace ((P ++ [S (S m)]) ++ [O; O; O; 1%nat]) with (P ++ [S (S m); O; O; O; 1%nat])
          by (rewrite <- app_assoc; reflexivity).
        apply (jonction_relique_v2 B P HP m n r). }
      left. apply sortie_k_retour; [apply MurK_111, MurK_refl | apply PS0_app_m, HP].
Qed.

(* ---------- 3. Enchainement : plongee, reliquat, liste gelee, jonction ---------- *)

(* Depuis un debut de plongee (front 1 0 0) sur le mur  1^(n0+1)  pose sur le reliquat et la liste gelee. *)
Theorem fond_jonction_relique Ls B n0 r : nz Ls -> 3 <= n0 ->
  exists K, rstack Ls (B <* [0;0]) <* [1]^^6 <* [0] <* [1]^^n0 <* [1] <{{A}} [1;0;0] *> r -->+ K
    /\ sortie_relique B (S n0) r K.
Proof.
  intros H Hn. destruct (jonction_relique B Ls (S n0) r H ltac:(lia)) as [K [HK Hs]].
  exists K. split; [| exact Hs]. eapply progress_trans; [apply fond_relique, H | exact HK].
Qed.

(* Tout debut de plongee de l'ensemble complete a le front  1 0 0. *)
Lemma DebutComplet_front c n R r : DebutComplet c n R r -> exists r', r = [1;0;0] *> r'.
Proof.
  intros [[k' [_ [ps [r0 [E _]]]]] | [[n' [r1 [_ E]]] | [[r1 E] | [m [r1 E]]]]].
  - exists (debris ps *> r0). exact E.
  - exists ([1]^^7 *> [0]^^(n' - 6) *> r1). exact E.
  - exists ([1;1;1;1;0] *> r1). rewrite E. reflexivity.
  - exists ([1;1;1;1] *> [1]^^(S m) *> r1). rewrite E. reflexivity.
Qed.

(* Depuis un debut de plongee de DebutComplet sur un mur W' de la grammaire posee sur le mur d'origine
   W = (reliquat, liste gelee) 1^(n0+1) : a travers les pieces (debris qs), le mur, le reliquat, la liste gelee et la
   jonction. *)
Theorem fond_jonction_relique_complet W' Ls B n0 c n R r : nz Ls -> 3 <= n0 ->
  MurK (rstack Ls (B <* [0;0]) <* [1]^^6 <* [0] <* [1]^^n0 <* [1]) W' -> DebutComplet c n R r ->
  exists qs r' K, r = [1;0;0] *> r' /\ W' <{{A}} r -->+ K /\ sortie_relique B (S n0) (debris qs *> r') K.
Proof.
  intros H Hn HM HD. destruct (DebutComplet_front c n R r HD) as [r' E]. subst r.
  destruct (plongee_murk _ W' HM) as [qs [_ Hp]].
  destruct (fond_jonction_relique Ls B n0 (debris qs *> r') H Hn) as [K [HK Hs]].
  exists qs, r', K. split; [reflexivity |]. split; [| exact Hs].
  eapply evstep_progress_trans; [apply Hp | exact HK].
Qed.

(* ---------- De sortie_k a la famille PM ---------- *)

(* Un retour PS0 est un retour PM, ou une fin de niveau par bloc vide qui plonge sur le meme mur
   (FermeturePM.sortie_ps0) : la sortie se lit dans PM. *)
Lemma sortie_k_pm W c (Hc : offset c) n R K : sortie_k W c n R K ->
  exists K', K -->* K' /\
    ( (exists W' Ls' j' k', MurK W W' /\ k' <= 4 /\ K' = retour_g W' c Ls' j' (n - k') R /\ PM Ls' j')
    \/ (exists W', MurK W W' /\ plongee_depuis W' K') ).
Proof.
  intros [[W' [Ls' [j' [k' [HW [Hk [E HL']]]]]]] | [W' [HW Hpl]]].
  - subst K. destruct (sortie_ps0 W' c Hc Ls' j' (n - k') R HL') as [K' [HK' Hres]].
    exists K'. split; [exact HK' |].
    destruct Hres as [[Ls'' [j'' [E' HM]]] | Hpl]; [left; exists W', Ls'', j'', k'; auto | right; exists W'; auto].
  - exists K. split; [apply evstep_refl |]. right. exists W'. auto.
Qed.

(* La sortie finale du fond reel avec reliquat : retour ordinaire de decalage 6, liste dans PM, sur un mur de la
   grammaire posee sur B ; ou debut de plongee sur un tel mur ; ou (Ls = [1]) debut de plongee sur B 1^7. *)
Definition arrivee_pm (B : side) (n : nat) (R : side) (K : Q * tape) : Prop :=
  (exists W' Ls' j' k', MurK B W' /\ k' <= 4 /\ K = retour_g W' 6 Ls' j' (n - k') R /\ PM Ls' j')
  \/ (exists W', MurK B W' /\ plongee_depuis W' K)
  \/ plongee_depuis (B <* [1]^^6 <* [1]) K.

Lemma sortie_relique_pm B n R K : sortie_relique B n R K ->
  exists K', K -->* K' /\ arrivee_pm B n R K'.
Proof.
  intros [Hs | Hpl].
  - destruct (sortie_k_pm B 6 ltac:(left; reflexivity) n R K Hs) as [K' [HK' Hres]].
    exists K'. split; [exact HK' |]. destruct Hres as [H | H]; [left; exact H | right; left; exact H].
  - exists K. split; [apply evstep_refl |]. right. right. exact Hpl.
Qed.

Theorem fond_jonction_pm W' Ls B n0 c n R r : nz Ls -> 3 <= n0 ->
  MurK (rstack Ls (B <* [0;0]) <* [1]^^6 <* [0] <* [1]^^n0 <* [1]) W' -> DebutComplet c n R r ->
  exists qs r' K, r = [1;0;0] *> r' /\ W' <{{A}} r -->+ K /\ arrivee_pm B (S n0) (debris qs *> r') K.
Proof.
  intros H Hn HM HD.
  destruct (fond_jonction_relique_complet W' Ls B n0 c n R r H Hn HM HD) as [qs [r' [K [E [HK Hs]]]]].
  destruct (sortie_relique_pm B (S n0) (debris qs *> r') K Hs) as [K' [HK' Ha]].
  exists qs, r', K'. split; [exact E |]. split; [| exact Ha].
  eapply progress_evstep_trans; [exact HK | exact HK'].
Qed.

(* ---------- Le mur pose directement sur la liste gelee (Fond.fond_niveau), depuis DebutComplet ---------- *)

(* Pour les listes gelee2 (JonctionBalayee) : a travers les pieces et le mur, puis la jonction connue. *)
Theorem fond_jonction_direct_complet W' Ls B n c n' R r : gelee2 Ls -> 16 + 4 * length Ls <= n ->
  MurK (rstack Ls (B <* [0;0]) <* [1]^^(S n) <* [1]) W' -> DebutComplet c n' R r ->
  exists qs r' K, r = [1;0;0] *> r' /\ W' <{{A}} r -->+ K /\ arrivee (8 + 4 * length Ls) n ([0;0] *> debris qs *> r') K.
Proof.
  intros Hg Hn HM HD. destruct (DebutComplet_front c n' R r HD) as [r' E]. subst r.
  destruct (plongee_murk _ W' HM) as [qs [_ Hp]].
  destruct (fond_jonction_gelee2 Ls B n ([0;0] *> debris qs *> r') Hg Hn) as [K [HK Ha]].
  exists qs, r', K. split; [reflexivity |]. split; [| exact Ha].
  eapply evstep_progress_trans; [apply Hp |]. unfold debut_plongee in HK. exact HK.
Qed.
