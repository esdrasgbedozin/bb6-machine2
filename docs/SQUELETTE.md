# Squelette du théorème final (F17) : la liste exacte de ce qui reste (11 décembre 2026)

Fichier Rocq : `Assemblage.v` (Claude Opus 5.5, sans Fable). Il compile avec toute la chaîne : 432 « Closed under the
global context » sur 432, aucun `Admitted`, aucun axiome.

**Ce qui est prouvé dans ce fichier** : le théorème final `machine2_ne_s_arrete_pas : ~ halts tm c0` (la machine 2
ne s'arrête jamais à partir du ruban vide), par `progress_nonhalt` de busycoq, **à partir de 4 hypothèses** (11 décembre au soir : `Budget` retiré ; `Ctx` et
`Plongee` écrits en Rocq ; premier domino prouvé par calcul fixe) écrits comme prémisses. `Print Assumptions` le montre : les pièces manquantes sont des prémisses du
théorème, pas des axiomes. La décision du 14 peut donc se faire sur cette liste, et rien d'autre.

## L'invariant en Rocq

- `Gauche W` (inductif, **écrit**) : le ruban vide, puis des pièces `MurK` (111, `mur_k m`, `mur_pont m`) et des
  couches de réveil (`mur_reveil_m`, loi D_m, 8 cas réguliers). Le mur de Phi y est (`Gauche_pieces_111`).
- `InvCompteur` : un retour au mur `retour_k W (k+1) c L j n R` avec `Gauche W`, décalage 6, 7 ou 2,
  liste PS0, au moins 4 zéros, `Ctx R`.
- `InvRemontee` : un compteur de remontée à queue vide sur `Gauche W`, au moins 4 zéros, `Ctx R`.
- `Collision` : un compteur à 3 zéros ou moins d'un obstacle (état intermédiaire).
- `P = Inv ou Collision ou Plongee` : le prédicat de la récurrence.

## Les 3 prédicats encore à écrire en Rocq

| Prédicat | Ce que c'est | Où il est déjà décrit |
|---|---|---|
| `Ctx` | le contexte droit : la pile des niveaux morts réécrits sur place | INVARIANT.md section 7, grammaire `CONTEXTE3B` (banc : 45 400 retours réels sur 45 400) |
| ~~`Budget`~~ (retiré le 11 décembre au soir) | la règle de budget des couches, remplacée par l'analyse selon p dans la jonction | `couche-jeune.md` : les configurations « artificielles » ne bloquaient qu'à cause de cette règle ; sans elle, elles reviennent dans l'invariant |
| `Plongee` | les débuts de plongée et l'entrée de Phi | `FondReel.DebutPlongee`, `FondReel2.DebutComplet` (déjà en Rocq, à relier à `Gauche`) |

## Les 5 hypothèses (une par flèche)

| Hypothèse | Flèche | Déjà prouvé | Reste à prouver |
|---|---|---|---|
| `H_F16_premier_domino` | ruban vide -> premier état de l'invariant | rien (mais `Phi.v` montre la méthode : calcul fixe) | le calcul fixe jusqu'au premier retour dans l'invariant |
| `H_F18_passage` | un passage | la liste : `FermetureK.fermeture_k`, `fermeture_pm_complete` (sans exception) | `Gauche` préservée par une pièce, `Ctx` inchangé, sortie en `Collision` quand il reste moins de 4 zéros |
| `H_collision` | une collision | réveils réguliers à marques quelconques (`ReveilIrregulier.reveil_k_m`), reliquat c = 6 (`Collision6`), vestige (`VestigeF8`), absorption c = 2 trou 0 | reliquats c = 7 et c = 2 (F7), naissances de c = 2 (F10), phase d'absorption des cas irréguliers de F22, listes à règle C ou sans passage, lien avec `Ctx` |
| `H_plongee` | une plongée | plongée à travers `MurK` (`PlongeeK.plongee_murk`), fonds sur les couches régulières (`ReveilGeneral.fond_*`, `BudgetPetit.fond_plein_exact`), Phi (`Phi.phi`) | couches D_m (m différent de 2), c = 7 et c = 2 en général, les 220 zéros de Phi à toute plongée jusqu'au ruban vide, l'écriture de `Plongee` |
| `H_F5_remontee` | la jonction | c = 6 avec p >= 5 (`Budget.fond_jonction_reveil_6_pm`), petits p (`BudgetPetit`), couche jeune recouverte c = 6 : fond exact à 3p + 5 zéros et première étape de jonction vers un retour de forme `InvCompteur` (`CoucheJeune.fond_couche_jeune_6`, `couche_jeune_6_retour`, `jonction_couche_jeune_6`), jonction complète pour p >= 4 (`couche_jeune_6_totale`), c = 2 trou 2 (`fond_jonction_couche_jeune_2_2`) | couches c = 7 et c = 2, c = 6 trou 2 ou 3 avec queue 0, couches jeunes recouvertes (p < 5) |

## Lecture pour la décision du 14

- La structure de la preuve est fermée : il n'y a pas d'autre pièce que ces 8 (3 prédicats, 5 hypothèses), et chacune
  a un énoncé précis.
- Le gros du travail restant est dans `H_collision` (plusieurs familles de collisions) et dans l'écriture de `Ctx`
  en Rocq, puis dans les preuves de préservation (`Gauche`, `Ctx`) le long de chaque flèche.
- Ce squelette ne dit pas encore si l'invariant est le bon : la question des 4 configurations « artificielles »
  (propriété des vraies histoires à ajouter, remarque d'Esdras du 11 décembre) reste ouverte.

## Risque et coût de chaque morceau (11 décembre 2026, estimation d'Opus, à discuter le 14)

Risque : une exception ou un invariant faux peut-il encore s'y cacher ? Coût : séances Fable (environ 2 h chacune)
et séances Opus. Les estimations de coût passées ont été trop optimistes : chaque séance a jusqu'ici ouvert un ou deux
sous-cas.

| Morceau | Risque | Pourquoi | Coût estimé |
|---|---|---|---|
| **Couches jeunes recouvertes** (p < 5 pièces `111` au-dessus d'une couche, recouverte par un réveil) : règle de budget retirée ; le cas est dans `H_F5_remontee` | **bas** (séance Fable 5, 11 décembre au soir) | prouvé pour c = 6 (`CoucheJeune.v` : fond exact à **3p + 5** zéros, et non 3p + 2, première étape de jonction ; banc exact 1 440 sur 1 440) et c = 2 trou 2 ; restent : le lien `Ctx`/`Gauche` du retour obtenu, p = 0 quand il reste moins de 4 zéros (collision), c = 7 (second fond), couches D_m | Opus 1 à 2, Fable 0 à 1 |
| 220 zéros de Phi à toute plongée jusqu'au ruban vide (`H_plongee`) : remplacé par la ligne « Phi avec obstacle » ci-dessus pour les 145 entrées à moins de 220 zéros | **haut** | `Budget.v` a montré que le simple comptage ne boucle pas (le tour suivant rencontre les débris) ; de vraies couches reposent sur le mur de 24 de Phi ; le premier fond avec reliquat est prouvé, pas le cas général | Fable 2, Opus 1 |
| **Phi avec obstacle** (famille de `H_plongee`, 11 décembre) : entrée sur le ruban vide avec moins de 220 zéros avant une liste figée ou des débris | **bas** (séance Fable 6, 12 décembre) | prouvé (`PhiObstacle.v`) : 12 zéros lus puis retour `[2; 0]` c = 2 (tout N >= 13 avec `Ctx`, 63 entrées réelles), 8 zéros et la vraie liste figée puis retour `[2; 3; 1; 0]` c = 2 (82 entrées) ; retours dans `Inv` (ou `Collision` pour N = 13 à 15). Restent : le lien d'un état `Plongee` général à l'entrée (traversée d'un mur `Gauche` quelconque, débris lus comme `Ctx`), N = 9 à 12 et obstacle quelconque à moins de 12 cases (jamais vus), loi générale à N = 8 (vue sur 50 listes, non prouvée) | Fable 0 à 1, Opus 1 |
| `Ctx` en Rocq, et sa conservation le long des flèches | **moyen** | grammaire exacte sur la réalité, mais élargie à la main pour les étapes de collision ; les preuves de conservation peuvent révéler des formes oubliées | Fable 1, Opus 2 |
| Collisions c = 7 et c = 2 : reliquats (F7), naissances de c = 2 (F10), phase d'absorption des cas irréguliers de F22 | **moyen** | ce ne sont pas des copies de c = 6 : les cas irréguliers (c = 7 et trou pair, c = 2 et trou 1) passent par une absorption puis un réveil contre une marque différente (loi D_m), les naissances de c = 2 donnent des listes hors de la famille PS (cinq blocs vides lus littéralement), et la seule couche hors grammaire du banc (graine 82) vient du cas c = 7 trou pair | Fable 2, Opus 2 |
| Fonds et jonction sur les couches c = 7 et c = 2 (`H_plongee`, `H_F5_remontee`) | moyen à bas | le second fond de c = 7 (7 zéros devant `1^7`) revient dans l'invariant au banc (72 cas sur 72), mais n'est pas prouvé ; c = 2 trou 2 est prouvé (forme de FondReel3) | Fable 1, Opus 1 |
| Listes à règle C ou sans passage au moment d'une collision | bas à moyen | formes de la carte (F19, F21) ; banc : aucune sortie | Opus 1 |
| `Plongee` en Rocq (relier `DebutComplet` à `Gauche`) | bas | définitions déjà en Rocq | Opus 1 |
| `H_F18_passage` : `Gauche` et `Ctx` conservés par un passage | bas | la liste est prouvée sans exception ; il reste la comptabilité des pièces | Opus 2 |
| `H_F16_premier_domino` | bas | calcul fixe, comme Phi | Opus 1 |
| Assemblage (relier les lemmes existants aux 5 hypothèses) | bas | mécanique, mais long | Opus 2 |

**Total estimé** (avec « Phi avec obstacle ») : environ 10 séances Fable et 14 séances Opus, sans compter les sous-cas qui apparaîtront.

**Désaccord avec l'avis d'Esdras sur c = 7 et c = 2** : bas risque pour les fonds et la jonction (copies de c = 6, et
le banc est net), mais **risque moyen pour les collisions** : c'est de là que sont venus le cas irrégulier hors
grammaire (c = 7, trou pair), la loi D_m et les listes hors PS des naissances de c = 2.


## Mise à jour du 11 décembre au soir (Opus, sans Fable)

- **`Ctx` écrit en Rocq** (`Assemblage.v` : `Queue`, `Image`, `Reste`, `CtxW`, `Ctx n R`), transcription de la grammaire
  `CONTEXTE3B`. **Miroir Python** transcrit constructeur par constructeur (`bb6/invariant/budget/ctx_miroir.py`) :
  même réponse que la grammaire du banc sur les 32 767 mots de longueur 0 à 14 (acceptés et refusés), et sur tous les
  vrais retours des passages 2 à 6 (tous acceptés).
- **`Plongee` écrit en Rocq** : la tête sur le haut d'un mur `Gauche`, un ruban droit `FondReel2.DebutComplet` (front,
  débris, reste du compteur mort, ou sortie de jonction), décalage permis, contexte `Ctx`. `DebutComplet` avait déjà été
  comparé au banc (55 débuts de plongée réels sur 55, `bb6/fond/README.md`).
- **Premier domino prouvé** (`premier_retour`, calcul fixe de 386 pas depuis le ruban vide ; `premier_domino` : ce retour
  est dans l'invariant : mur de 3 uns, liste [3; 0], queue T0 de décalage 6, ruban vide ensuite). L'hypothèse
  `H_F16_premier_domino` disparaît.
- Chaîne recompilée : 434 « Closed under the global context » sur 434 ; le théorème final n'a plus que **4 hypothèses**
  (`H_F18_passage`, `H_collision`, `H_plongee`, `H_F5_remontee`). Aucune hypothèse affaiblie : les prédicats ont été
  rendus concrets, et l'invariant n'a perdu que la règle de budget (décision d'Esdras, analyse selon p dans la jonction).

- **Séance Fable 5 (11 décembre au soir, troisième séance du jour, autorisée exceptionnellement)** : `CoucheJeune.v`
  (17 énoncés ; contrôle Opus : 451 « Closed » sur 451). Le fond sur une couche jeune recouverte a **3p + 5 zéros**
  (la pièce `111` posée par le réveil qui recouvre reste sur le mur). Correction de `Assemblage.Collision` sur sa
  remarque : contexte lu avec au moins un zéro devant (`Ctx (S g) R`), ce qui élargit `Collision` (hypothèse de collision
  plus exigeante, pas plus faible). À faire : les lemmes de conservation de `Ctx` le long des flèches (la remarque de
  Fable vaut aussi pour la consommation des zéros).

- **Séance Fable 6 (12 décembre, environ 216 k jetons)** : `PhiObstacle.v` (26 énoncés ; contrôle Opus : 463 « Closed »
  sur 463). Le calcul depuis le ruban vide ne lit que 12 zéros (ou la liste figée réelle et 4 zéros) avant le premier
  retour : énoncés généraux dans le reste du ruban. Aussi `Ctx_moins_k` (retirer des zéros de tête en en gardant au
  moins 2) et `Ctx_reste`, utiles pour la séance 7 (passage). `PhiObstacle.v` est compilé après `Assemblage.v` (il
  utilise `Inv`), sans modifier `Assemblage.v`.

- **12 décembre, Opus (banc) et séance Fable 7** : **`Assemblage.Inv` contient des configurations qui s'arrêtent**
  (contexte finissant par une queue `1^2`, un zéro, un îlot `111` ; ex. `[3; 0]` c = 6, 4 zéros,
  `R = 1^4 0 1^7 0 1^2 0 1^3`, arrêt au pas 335 ; motif absent des 44 981 vrais contextes ; détail
  `bb6/invariant/resultats/arbre-entree.md`). Les 4 hypothèses ne peuvent pas être toutes vraies avec ce `Ctx` : **à
  resserrer** (décision d'Esdras). Risque de la ligne « `Ctx` en Rocq, et sa conservation » : **haut**.
  Séance Fable 7 : `Passage.v` (18 énoncés, 475 « Closed » sur 475) : `passage_P_coin` sans hypothèse (le passage mène à
  Inv, Collision, Plongee ou un « coin » c = 2, j = 0, 0 zéro devant une queue morte `11`), `passage_P` = énoncé exact de
  `H_F18_passage` sous l'hypothèse du coin ; `Ctx_4_1` (retirer 4 zéros garde un contexte sauf devant `0 0 11`). Reste du
  passage : le coin pour les listes qui ne finissent pas par x + 2, 0 ; à refaire sur le Ctx resserré (même structure).

- **Séance Fable 8 (12 décembre, piste « histoire », troisième séance du jour autorisée exceptionnellement)** :
  `CtxHistoire.v` (9 énoncés ; chaîne : 484 « Closed » sur 484) et `bb6/invariant/histoire/`. Ctx défini par l'histoire
  (strates : image exacte d'un mur mangé, reste d'un niveau mort, 4 zéros). Critères d'Esdras : (1) définition : faite ;
  (3) vrais contextes : 44 981 sur 44 981 (variante sans les 4 zéros ; 123 refusés avec) ; (2) **sûreté : échec**,
  7 736 arrêts sur 236 millions de configurations (34 cases, 774 compteurs), tous avec une queue morte `11`
  (`0 0 11`, `111 0 11`) ; sans queue morte `11` (ablation) : 20 arrêts, tous avec le compteur `[1]` c = 7 j = 1 et
  5 zéros ; (4) conservation : non mesurée. **Ce qui bloque** : la loi qui lie la queue morte laissée par la mort
  d'un niveau (`FondReel.reste_queue`, `0 1^(3j') 0 1^c'`) à ce niveau (réalité : c' = 2 seulement avec j' = 4,
  `1^12 0 11`), et un lien entre le compteur `[1]` c = 7 j = 1 et son contexte. Risque de la ligne `Ctx` : **haut**.
