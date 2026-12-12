# Invariant global de la machine 2 (version 0, 10 décembre 2026)

Machine `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`. Rédaction : Claude Opus 5.5 (aucune séance Fable), à la demande
d'Esdras : écrire la grammaire de **toutes** les formes de ruban au retour au mur, puis la tester d'un bloc sur la vraie
machine, au lieu de découvrir les exceptions une à une.

Outil exact : `bb6/invariant/inv.py` (analyseur, testé par `test_inv.py`), bancs : `bb6/invariant/releve_reel.py`
(vraies trajectoires, passages 2 à 6), `bb6/invariant/banc_fermeture.py` (configurations générées). Résultats : section 5.

## 1. Le but : une seule récurrence

Le théorème final `~ halts tm c0` s'obtiendra par `progress_nonhalt` (busycoq) avec un prédicat `Inv` sur les
configurations complètes tel que :

1. le ruban vide mène (calcul fixe, premier domino F16) à une configuration de `Inv` ;
2. de toute configuration de `Inv`, la machine atteint, en au moins un pas et sans s'arrêter, une configuration de
   `Inv`.

Les configurations intermédiaires (pendant un passage, une plongée, une collision, Phi) n'ont pas besoin d'être dans
`Inv` : chaque flèche de la carte va d'un retour au mur à un autre. `Inv` ne contient donc que des **retours au mur**.

## 2. Forme d'un retour au mur

État A, tête sur un 0 ; le ruban se lit `GAUCHE · [0] · DROITE` :

- **DROITE** = `1^(3k+1)` (marque k >= 1) · `blocks(L)` · queue · `0^n` · `R`, avec deux lectures admises :
  - **compteur** : queue `0 1^(c + 3j)`, c dans {6, 7, 2}, liste L dans `PS0` (`PM.v` ; `PS0 L` = `PS L` ou
    `L = 0 :: L'` avec `PS L'`) : c'est `DefsK.retour_k W k c L j n R` ;
  - **compteur de remontée à queue vide** (au fond, carte F5) : marque 1, L quelconque (liste gelée redéployée),
    pas de queue : `B {{A}}> 0 1111 blocks(L) 0^n R` ;
  - dans les deux cas **n >= 4** zéros (ou le ruban vide ensuite). Un retour avec moins de 4 zéros avant un obstacle
    est un début de collision (F1z) : il n'est pas dans `Inv`, la collision est une flèche (F7, F8, F10, F22).
- **GAUCHE** (lue du bord gauche, ruban vide au-delà, jusqu'à la tête) est un mot du langage

  `GAUCHE ::= PIECE* (REVEIL PIECE*)*`

  - `PIECE` : une pièce de la grammaire `FermetureK.MurK`, posée sur ce qui précède :
    `111` (P111), `1 (110)^m 11` (`mur_k m`), `1 (110)^m 1110` (`mur_pont m`) ;
  - `REVEIL` : une couche de réveil (`ReveilGeneral.mur_reveil`), posée sur un mur : `00`, une liste gelée
    `rstack L'` (chiffres `1 (110)^v`, v >= 0, chiffre nul compris), puis `1 (110)^j` et le suffixe de
    `debris_reveil` du cas (c, g) :

    | (c, g) | suffixe (lu de gauche à droite) |
    |---|---|
    | (6, 0) | `11` |
    | (6, 1) | `1110 11` |
    | (6, 2) | `1110 1110 110 11` |
    | (6, 3) | `1110 1110 1110 11` |
    | (7, 1) | `0 1110 11` (le `0 0` intérieur) |
    | (7, 3) | `1110 1110 0 1110 11` |
    | (2, 2) | `1^6 0 11` (le reliquat de FondReel3) |
    | (2, 3) | `1^7 0 11` |

  La couche de réveil commence par `111 00` : le `111` est la pièce posée par le passage de collision
  (`W <* [1;1;1] <* [0;0]`). Le mur de Phi (`1^165` sur le ruban vide) est une suite de pièces `111`.
- **R** (contexte droit) : non contraint dans cette version. Il est fait de ce qui reste au-dessus des fonds :
  anciens compteurs figés (marque fondue `1^7` suivie de blocs : forme F22), débris de pièces mangées
  (`000`, `0 1^(3m) 0 0`, `0 1^(3m) 0 111`, `PlongeeK.debris`), reliquats `1^6`, vestiges `1^6 0^6 1^.. 0 1^..`.

Ce que la version 0 **ne contient pas encore** (à décider avec les bancs) : les contraintes de budget (longueur des
murs au-dessus d'une couche, nombre de zéros au fond : `Budget.v`), la forme exacte de R, le lien entre R et la
gauche (un reste à droite correspond à une couche à gauche).

## 3. Les flèches attendues, et leurs lemmes

| Depuis une configuration de `Inv` | Arrivée | Lemmes (carte) |
|---|---|---|
| compteur, n >= 4 | passage : même forme, mur + une pièce | `FermetureK.fermeture_k`, `fermeture_pm_complete` (F18, F19, F21) |
| fin de niveau (bloc vide en tête, `[1, 0]`) | plongée à travers les pièces | `PlongeeK.plongee_murk` (F2, F3) |
| plongée jusqu'à une couche de réveil | fond : compteur de remontée (queue vide) sur le mur sous la couche | `ReveilGeneral.fond_reveil_6`, `fond_reveil_7_*`, `FondReel3`, `Fond.fond_niveau` (F4, F6) |
| compteur de remontée à queue vide | jonction : compteur dans PM, ou plongée | `Jonction*`, `Budget.fond_jonction_reveil_6_pm` (F5) |
| plongée jusqu'au ruban vide | Phi : compteur sur `1^165` | `Phi.phi`, `Budget.phi_219` (F12) |
| compteur, n < 4 avant un reste | collision : réveil, absorption, naissance de c = 2 | `ReveilGeneral.reveil_general` (F22), `Collision6` (F7), F8, F10 (banc) |

## 4. Questions que les bancs doivent trancher

1. Les vraies trajectoires (passages 2 à 6) restent-elles dans `Inv` à chaque retour vu ?
2. Depuis des milliers de configurations tirées dans `Inv`, la machine revient-elle toujours dans `Inv` ? Sinon,
   quelles sorties, regroupées par type ?
3. Les sorties viennent-elles de configurations réelles, ou de combinaisons que la machine ne fabrique pas (à exclure
   de `Inv` par une contrainte de budget ou de forme) ?

## 5. Résultats des bancs (10 décembre 2026, Opus ; fichiers dans `bb6/invariant/resultats/`)

### 5.1 Vraies trajectoires (passages 2 à 6, jusqu'à 5 x 10^61 pas)

`releve_reel.py` : chaque retour possible vu en pas exact par le simulateur hybride est classé (les retours sautés par
les accélérations sont des passages par les règles prouvées A, B, C, ou des sauts de cycle).

- **45 400 retours dans l'invariant**, dont 68 compteurs de remontée à queue vide ;
- **413 retours hors invariant, tous du même type** : moins de 4 zéros devant un obstacle (collision en cours,
  exclue par construction), chacun suivi d'un retour dans l'invariant ;
- **aucune autre sortie** : aucun mur hors grammaire, aucune liste hors PS0, aucun compteur illisible.
- Les 5 débuts de niveau des passages 2 à 6 (gauches de 25 à 859 suites, avec des couches de réveil empilées) sont
  dans la grammaire.

### 5.2 Configurations générées (vraie table, `pas.c` contrôlé contre `liste2.TABLE` sur 100 000 pas)

Chaque configuration est suivie de transition en transition (prochaine configuration de l'invariant) jusqu'à
10 millions de pas.

| Profil | Configurations | Transitions réussies | Arrêts | Blocages | Détours (retours hors invariant traversés) |
|---|---|---|---|---|---|
| « budget » (mur de base >= 219 uns, au moins 5 pièces `111` au-dessus de chaque couche) | 900 | 14 649 296 | 0 | 0 | collisions 12 202 ; mur hors grammaire 211 (2 configurations) ; compteur illisible 2 |
| « libre » (tailles quelconques) | 300 | 5 681 250 | 0 | **5** | collisions 64 628 |

Événements traversés (profil budget) : 5 566 transitions avec plongée, fond ou jonction ; 4 752 plongées jusqu'au
ruban vide (Phi).

**Les 5 blocages du profil libre** : la plongée atteint le ruban vide avec trop peu de zéros à droite ; la tête part
alors vers la gauche sur le ruban vide en écrivant `1111 00` sans fin (aucun retour au mur en 3 millions de pas). C'est
exactement l'hypothèse des 220 zéros de `Phi.phi` qui manque : **le budget de zéros doit faire partie de
l'invariant** (le profil budget, qui le respecte, n'a aucun blocage).

### 5.3 Ce que cela dit (lecture honnête)

1. **Aucune forme nouvelle dans la réalité** : sur les passages 2 à 6, tout retour vu est dans l'invariant ou en
   collision.
2. **Les sorties à prouver sont des détours, en petit nombre de types** :
   - les collisions (moins de 4 zéros) : F7, F8, F10, F22 et leurs cas irréguliers, déjà connus ;
   - un mur hors grammaire transitoire (2 configurations générées sur 900 ; motif `0 11 0 1^8 0 11 0 11 0 11 ...` au
     sommet), à tracer ;
   - un compteur illisible transitoire `1^7 0 1^4` (2 fois), à tracer ;
   - le budget de zéros de Phi (profil libre seulement).
3. **Limites de ce banc** : la version 0 est permissive (contexte droit libre, liste quelconque pour la remontée à
   queue vide) ; « revenir dans l'invariant » ne dit pas par quels lemmes ; les configurations générées sont petites
   (les budgets à grande échelle ne sont vus que dans les vraies trajectoires) ; le générateur du contexte droit est
   une hypothèse (anciens compteurs figés, débris, reliquats, vestiges).

## 6. Version resserrée (version 2, 10 décembre 2026, soir ; Opus seul)

### 6.1 Ce qui est ajouté

- **Contexte droit** = ce que laisse une plongée (`FondReel.DebutPlongee`), répété : des débris de pièces
  (`000`, `0 1^(3m) 0 0`, `0 1^(3m) 0 111`), puis le reste du compteur mort : liste figée `1^(3k+1)` blocs queue
  (k >= 2, `reste_vide`), ou queue fusionnée `0 1^(3j) 0 queue` (`reste_queue`), ou un reste de jonction
  (`1^7`, `1111`, `1111 1^(m+1)` : `FondReel2.SortieJonction`). Un vestige `1^6 0^6 1^x 0 1^y` est un débris suivi
  d'une queue fusionnée ; un reliquat `1^6` est le débris d'une pièce `mur_k 2`.
- **Budget** : une couche de réveil recouverte par une autre a au-dessus d'elle au moins 5 pièces `111`
  (l'hypothèse « p >= 5 » de `Budget.fond_jonction_reveil_6_pm`). La couche du haut est libre (niveau en cours).
- Essai écarté : « mur de base >= 219 uns dès qu'une couche existe » est **faux dans la réalité** (1 402 retours
  réels hors règle, jusqu'à 10^61 pas) : de vraies couches reposent sur le mur de 24 uns de Phi (premier fond de
  `FondReel3`). Le seuil de 220 zéros de Phi n'est donc pas une longueur de mur fixe.

### 6.2 Résultats

| Banc | Résultat |
|---|---|
| Vraies trajectoires, passages 2 à 6 | **45 400 retours sur 45 400 dans l'invariant** ; 413 collisions en cours (exclues par construction), toutes suivies d'un retour dans l'invariant ; **aucune sortie** ni de contexte, ni de budget, ni de mur |
| Configurations générées, profil budget (600, contexte tiré dans la grammaire) | 6 970 646 transitions ; **aucun arrêt** ; 393 chaînes complètes ; 206 chaînes sorties par le budget ; 1 blocage ; détours : collisions 5 921, contexte hors grammaire 337, mur hors grammaire 6 689 (quelques configurations) |
| Configurations générées, profil libre (200) | 2 670 193 transitions ; aucun arrêt ; 5 blocages (plongée jusqu'au ruban vide sans assez de zéros, comme en version 0) |

### 6.3 Lecture honnête

1. **Sur la réalité, la version 2 est exacte** : aucun retour réel n'en sort.
2. **Sur des configurations générées, elle n'est pas fermée** : trois familles de sorties, jamais vues dans la
   réalité :
   - **budget** : un réveil recouvre une couche jeune (moins de 5 passages) : le compteur réveillé heurte un
     nouvel obstacle trop tôt ;
   - **contexte après collision** : des restes de collision (par exemple `1^12 0 0 1 0 1^6 0 1^13`,
     `1^3 0^12 1^3`) que la grammaire du contexte ne décrit pas ;
   - **mur après collision à marque k >= 2** (le détour tracé : collision juste après E1, marque `1^10`) ; une
     collision réelle à marque 2 a été vue une fois (passages 2 à 6), sans sortie.
3. Cause commune : le générateur combine librement un compteur, un mur et un contexte. Dans la réalité, le contexte
   droit d'un compteur est **exactement** ce que sa propre plongée a laissé : il est **couplé** à la gauche (les
   couches) et à l'histoire du niveau. La version 2 ne contient pas ce couplage. C'est la prochaine étape si l'on
   veut un invariant fermé : soit décrire le couplage, soit prouver les lemmes de collision pour tous les contextes
   de la grammaire (plus de lemmes, mais chacun plus simple).

### 6.4 Les deux détours inconnus de la version 0 (tracés, `bb6/invariant/tracer_detour.py`)

- **Mur hors grammaire** : collision d'un compteur qui porte encore la marque généralisée `1^10` (juste après E1)
  avec un reste : la couche laissée (`0 11 0 1^8 0 11 0 11 ...`) n'est aucune des 8 couches de réveil. Dans la
  réalité (passages 2 à 6) : les collisions se font à marque 1 (384), à marque seule `1^13` (28, compteurs de
  remontée vides), et une fois à marque 2 ; jamais à marque 3. Possible en principe : il faudra un lemme de réveil à
  marque k (généralisation de `reveil_general`, comme `fermeture_k` l'a été de la famille) ou une preuve que cela
  n'arrive pas.
- **Compteur `1^7 0 1^4`** : étape intermédiaire d'une collision avec un reste `1^6` (F7, c = 2) : la configuration
  d'après est dans l'invariant. Pas une forme nouvelle : une étape à l'intérieur d'une flèche de collision.

## 7. Version 3 : le couplage du contexte droit avec l'histoire (10 décembre 2026, nuit ; Fable 5.1, sous-agent)

Outils : `bb6/invariant/inv3.py` (prédicat `classer_v3`, générateur par histoire `Histoire`), `banc_v3.py` (banc de
fermeture sur configurations couplées), `releve_couplage.py` (vraies trajectoires, mesure du couplage). Résultats
dans `bb6/invariant/resultats/v3-*`. Aucun fichier `.v` touché ; rien ici n'est prouvé.

### 7.1 Le couplage, tel qu'il se lit sur les vraies trajectoires

Le ruban d'un retour au mur est **l'empilement des niveaux morts, réécrits sur place**.

1. **Une plongée réécrit sur place le mur qu'elle mange**, pièce par pièce et sans déplacer rien : `111` -> `000`,
   `mur_k m` -> `0 1^(3m) 0 0`, `mur_pont m` -> `0 1^(3m) 0 111` (mêmes longueurs : c'est `PlongeeK.debris`, lu
   comme une image). Le compteur mort reste lui aussi sur place (`reste_vide` : marque fondue `1^7`, blocs, queue ;
   ou `reste_queue`), puis viennent les n zéros qu'il avait devant lui, puis son propre contexte, intact.
   Conséquence vérifiable : dans le contexte droit, **un trou entre deux débris de pièces a une longueur multiple
   de 3** (image des pièces `111` mangées entre deux marques E2). Mesuré sur les passages 2 à 5 (15 117 retours dans
   l'invariant) : les formes `D6 Z0 D6 Z0 ...` (reliquats `1^6` séparés de trous multiples de 3, image des cascades
   `1^a 0 11 0 1^b 0 11 0 ...`) dominent ; **147 retours (1 %) violent la règle**, tous dans le régime c = 2 ou
   juste après un fond, avec les motifs fixes de Phi et de la jonction (`1^6 0^6 1^3 0 1^6`, `1^3 0^5 1^7 0 1^6`,
   `1^6 0 0 1^6 0 1^7`) : ce sont les reliquats du calcul fixe F12, pas un mécanisme nouveau.
2. **Au fond** (plongée arrêtée sur une couche `00 rstack(L') ... SUF 11`), le compteur de remontée reçoit la liste
   L' (blocs de même longueur que `rstack(L')`), et son contexte est : les zéros issus du suffixe de la couche et du
   mur neuf `11 1^(3p)` (soit le budget `3p + 2` de `Budget.v`), puis l'image des pièces non `111` du mur mangé
   (débris, dans l'ordre du mur), puis le reste du compteur mort, puis ses n zéros, puis son contexte. Le contexte
   d'un compteur de remontée est donc **entièrement déterminé par le mur qui était au-dessus de la couche et par le
   compteur qui est mort dessus**. Mesuré : au fond, n est multiple de 3 dans 53 cas sur 55 (le `0 1111` et le `00`
   se compensent), les deux autres sont des fonds de Phi.
3. **Au réveil** (collision avec une liste figée `1^7 blocs 0 queue` en tête du contexte, F22) : le compteur courant
   est gelé dans une couche posée sur son mur (`111 | 00 rstack(L) 1 (110)^j SUF(c, g)`), la liste figée repart sur
   le mur neuf `11`, et **le contexte du compteur réveillé est exactement ce qui suivait la liste figée** : les n
   zéros que le compteur mort avait devant lui à sa mort, puis le contexte de ce compteur mort. Les réveils successifs
   font donc remonter la pile des contextes d'un cran à chaque fois : le contexte d'un compteur à m couches est le
   contexte laissé par le niveau mort il y a m plongées.
4. **Phi** (plongée jusqu'au ruban vide) : l'image du mur de base est entièrement en zéros (si le mur n'a que des
   pièces `111`) et le nouveau mur `1^165` plus le compteur fixe en recouvrent les 186 premières cases (48 cases de
   plus à gauche, puis 165 + corps) ; le reste de l'image, le reste du compteur mort et son contexte suivent.

Collisions réelles (passages 2 à 5, 254 cas) : toutes à marque 1 et décalage 6, trou 1 ou 2, sur un reliquat
(`1^6` : 128, `1^12` : 49, `1^3` : 54, `1^9` : 2) ; aucune liste figée heurtée en pas exact (les réveils du passage 6
sont dans `v2-reel-p2-p6.json` : 384 à marque 1, 1 à marque 2). Les 19 lectures « marque `1^13` à queue vide »
sont l'étape intermédiaire de Phi (`1^13` sur le mur de 5), pas des collisions.

### 7.2 Définition de la version 3

`Inv3` = compteur lisible (marque k >= 1, liste PS0, queue c dans {6, 7, 2} ou queue vide à marque 1, n >= 4 zéros)
et mur dans `GAUCHE2` (grammaire des murs avec le budget des couches recouvertes), **et** contexte droit dans la
grammaire stratifiée

    CONTEXTE3 ::= STRATE* 0* IMAGE 0*
    STRATE    ::= 0* IMAGE RESTE
    IMAGE     ::= (000)* ( ILOT (000)* )*          image sur place d'un mur MurK
    ILOT      ::= 0 (111)+ 0 0 | 0 (111)+ 0 111    débris d'une pièce mur_k m ou mur_pont m
    RESTE     ::= reste_vide | reste_queue | reste de jonction (comme en version 2)

La différence avec la version 2 : les zéros d'une strate sont libres **seulement avant l'image** (ce sont les n
zéros du compteur mort) ; à l'intérieur de l'image, les trous sont des multiples de 3.

Le **générateur par histoire** (`inv3.Histoire`) ne tire plus compteur, mur et contexte indépendamment : il part
d'un mur de base et d'un compteur sur le ruban vide, puis applique des événements (passages : une pièce par passage,
3 zéros de moins ; plongée : image sur place, reste, fond sur la couche ou Phi ; réveil régulier (c, g) ; absorption
d'un reliquat), en tenant la pile des couches, des murs et des contextes. Profil « budget » : mur de base de 73 à 90
pièces et au moins 5 passages après chaque réveil (le budget observé) ; profil « libre » : tailles quelconques.

### 7.3 Résultats des bancs

| Banc | Résultat |
|---|---|
| Configurations couplées, profil budget, graines 71 et 73 (600 configurations, 20 transitions chacune) | 11 629 transitions ; **aucun arrêt, aucun blocage, aucun mur hors grammaire** ; 573 chaînes complètes, 27 sorties par le budget ; détours : collisions 900, contexte hors grammaire v3 591 |
| Configurations couplées, profil libre, graine 72 (150) | 2 983 transitions ; aucun arrêt ni blocage ; 148 chaînes complètes, 2 sorties par le budget ; détours : collisions 73, contexte v3 159 |
| Vraies trajectoires, passages 2 à 5 (`v3-couplage-reel-p2-p6.json` ; le passage 6 tournait encore à la fin de la séance, le script réécrit le fichier quand il finit) | 15 117 retours dans l'invariant v2, 254 collisions ; couplage mod 3 vérifié sur 99 % des contextes, les 147 exceptions sont les reliquats fixes de Phi |

Lecture par type de sortie :

- **Mur hors grammaire : disparu** (6 689 détours en version 2, 0 en version 3). La famille (c) de la version 2
  venait de contextes tirés au hasard devant un compteur à marque généralisée.
- **Contexte hors grammaire v3** (détours, jamais une sortie de chaîne : la configuration suivante est dans Inv3) :
  motifs `1^6 0^13 1^3 0^9 1^17 0^26 1^9 0 1^8`, `1^6 0^7 1^3 0^6 1^16 0 1^2`, `1^3 0^10 1^6 0 1^3 0^9 1^7 0 1^9 00 1^2`.
  Ce sont des contextes **pendant** une collision ou juste après une absorption de reliquat (queue en cours de
  réécriture) : la grammaire stratifiée est trop stricte d'une case ou deux sur ces étapes intermédiaires, comme les
  reliquats de Phi dans la réalité. À élargir (image + motifs fixes de Phi et d'absorption), pas un mécanisme nouveau.
- **Budget des murs (sortie de chaîne, 29 sur 750)** : un réveil recouvre une couche jeune. Dans tous les exemples,
  l'histoire contient un Phi : le compteur fixe de Phi (corps de 45 cases) n'a devant lui que l'image du mur de
  base (73 à 90 pièces, moins les 186 cases recouvertes) avant le reste du compteur mort, il le heurte en quelques
  passages, et le compteur réveillé heurte à son tour. **Le couplage ne suffit pas à fermer le budget** : il manque
  la propriété dynamique « une liste réveillée fait au moins 5 passages avant la collision suivante », qui dans la
  réalité tient par l'échelle (le mur de base d'un Phi réel fait 4^k cases, pas 219). Formulation candidate pour
  Inv3 : la place entre deux restes consécutifs du contexte (et entre le compteur et le premier reste) est au moins
  5 passages (17 cases plus la croissance du corps), ou bien le premier obstacle est un débris.

### 7.4 Collisions à marque généralisée k >= 2 (question 4)

- Dans les bancs couplés, la plupart des « marques k >= 2 » comptées en collision sont des lectures « queue vide »
  d'un compteur ordinaire (`1^7 blocs` lu comme une marque fondue) : lectures ambiguës, pas des collisions à marque k.
- **Vraies collisions à marque k >= 2 (avec queue) vues** : `k = 4, c = 7, g = 1, reliquat 1^12` (2 fois, graine 71),
  `k = 4, c = 7, g = 1, reliquat 1^6` (graine 73), `k = 3, c = 6, g = 1, reliquat 1^9` (graine 71), `k = 2, c = 6,
  g = 1, îlot 1^11` (graine 72). Toutes sur un **reliquat**, jamais sur une liste figée ; toutes les chaînes
  concernées sont revenues dans Inv3 sans mur hors grammaire. Dans la réalité : une seule collision à marque 2 en
  45 400 retours, jamais à marque 3.
- Réponse (ii), argument par le couplage : la marque `1^(3k+1)`, k >= 2, naît d'une fusion `1 0` en tête (E1, F19)
  et ne dure qu'**un passage** (F21 : `fermeture_k` rend la marque 1 sur `mur_k (k-1)`). Une collision à marque k
  exige donc que l'obstacle soit à moins de 4 zéros au retour qui suit immédiatement E1. Dans une configuration
  couplée, le premier obstacle d'un compteur de niveau est un débris de pièce (image du mur mort) : la collision à
  marque k sur un **reliquat** est possible (vue au banc, sans sortie) ; une liste figée n'est atteinte qu'après
  l'image complète du mur mort, donc après au moins autant de passages que ce mur avait de pièces, et la marque est
  redevenue 1 bien avant. Le réveil à marque k (couche `0 11 0 1^8 0 11 ...` de la version 0) n'a donc pas lieu dans
  une configuration couplée ; il faut encore prouver « collision à marque k sur un reliquat rend Inv3 » (banc : oui).
  Ce n'est pas une preuve : c'est un argument de couplage avec les éléments du banc.

### 7.5 L'invariant ferme-t-il ?

Sur les vraies trajectoires, oui (version 2 exacte, couplage mod 3 vérifié à 99 %, exceptions = Phi). Sur les
configurations couplées : **aucun arrêt, aucun blocage, aucun mur hors grammaire** ; deux sorties restent :
la grammaire du contexte trop stricte sur les étapes intermédiaires de collision (à élargir, mécanique) et **le
budget après Phi**, qui demande une propriété dynamique sur les listes réveillées que ni la version 2 ni le
couplage seul n'expriment. Règle d'arrêt : **non déclenchée** (aucun mécanisme nouveau ; tout ce qui a été vu est
décrit dans la carte : F7, F12, F21, F22).

### 7.6 Contrôle indépendant (Opus, 11 décembre 2026)

- Vraies trajectoires, passage 6 compris (`releve_couplage.py`) : **45 400 retours dans l'invariant**, 413 collisions
  en cours.
- Même banc, graines nouvelles, **chaînes de 5 000 transitions** au lieu de 20 (graines 81 à 84, 600 configurations,
  2 633 132 transitions, fichiers `v3-controle-long-*.json`) :
  - **aucun arrêt, aucun blocage** ;
  - 75 chaînes sur 600 (12,5 %) sortent par le budget des murs (un réveil recouvre une couche jeune) ;
  - détours de contexte v3 : 1 805 (restes de collision, grammaire trop stricte de quelques cases) ;
  - **3 337 détours « mur hors grammaire » dans une configuration** (graine 82, n° 65, après « plongée, Phi,
    passages 7 ») : une couche `... 0 11 0 11 0 1^11 0 11 0 11 0 11 ...`, de la même famille que la couche des
    collisions à marque généralisée de la version 0 ;
  - collisions à marque k >= 2 **sur une liste figée** : environ 100 à k = 2, 28 à k = 4, 5 à k = 3 (lectures du banc).
- **Correction de la conclusion 4** : l'argument « une collision à marque k >= 2 n'atteint jamais une liste figée dans
  une configuration couplée » n'est pas confirmé par les chaînes longues. Il reste à trancher si ces lectures sont de
  vraies collisions à marque k (ou des lectures « queue vide » ambiguës) et à décrire la couche de la graine 82.

### 7.7 Les collisions « à marque k >= 2 sur une liste figée », suivies case par case (Opus, 11 décembre 2026)

Outil : `bb6/invariant/suivre_marques.py` (mêmes graines 81 à 84, chaînes de 5 000 transitions ; résultats
`v3-marques-*.json`). Pour chaque retour lu ainsi, on compare avec le dernier retour dans l'invariant (position de la
tête, marque et liste du compteur d'alors) et on regarde ce qui entoure la tête.

- **127 cas sur 132 sont des lectures ambiguës, pas des collisions** : la lecture retenue est « queue vide »
  (c = None) devant `1^7 0^n` ou `1^13 0^n`, avec n souvent grand (jusqu'à 14 248 zéros). `1^7 0^n` est l'étape
  intermédiaire de la jonction pour la liste [1] (`FondReel2.jonction_1_debut` : `1 0 0 1^7 0^(n-6)`) ; `1^13 0^n`
  est une étape intermédiaire de Phi. Le banc les comptait comme collisions par erreur de classement.
- **5 cas sur 132 sont de vraies collisions à marque 3** (`1^10`, juste après E1), avec queue (c = 6 ou 7), à 1 ou
  2 zéros d'une liste figée (`1^7` ou `1^10`). Aucune à marque 2 ou 4 et plus. Dans la réalité (passages 2 à 6) :
  aucune à marque 3.
- **La couche hors grammaire de la graine 82 (n° 65) ne vient pas d'une marque k >= 2** : c'est une collision à
  marque 1, c = 7, à 2 zéros d'une liste figée `1^7`, c'est-à-dire le **cas irrégulier connu de F22** (c = 7 et trou
  pair : absorption puis réveil). La couche qu'il laisse (`0 11 0 11 0 1^11 0 11 0 11 0 11 0 111`) n'est pas parmi
  les 8 couches régulières : il faut l'ajouter à la grammaire avec le lemme des cas irréguliers.

### 7.8 Élargissement mécanique du contexte droit (Opus, 11 décembre 2026)

- Règle ajoutée (`inv3.CONTEXTE3B`, utilisée par défaut) : hors des restes de compteurs morts, toute suite de uns a
  une longueur multiple de 3 et est séparée par au moins un zéro (image d'un mur mangé, éventuellement retouchée par
  une collision) ; les restes gardent leur forme exacte. Elle accepte les 48 détours de contexte relevés.
- Banc corrigé : une marque seule devant des zéros (`1^7 0^n`, `1^13 0^n`) est classée « étape intermédiaire
  (jonction ou Phi) », plus comme collision.
- Résultats (graines 81 à 84, chaînes de 5 000 transitions, 600 configurations, 2 643 287 transitions) : **aucun
  arrêt, aucun blocage** ; détours de contexte : **5** (au lieu de 1 805) ; 73 chaînes sorties par le budget ;
  3 337 détours de mur dans une seule configuration (cas irrégulier c = 7, trou pair, section 7.7).
- Vraies trajectoires (passages 2 à 6, `releve_reel_v3.py`) : **45 400 retours sur 45 400** dans l'invariant élargi.

### 7.9 Séance Fable 2 : réveils manquants (11 décembre 2026 ; contrôles Opus)

- **Prouvé en Rocq** (`ReveilIrregulier.v`, 38 énoncés, sans `Admitted` ; recompilation Opus : 381 « Closed under
  the global context » sur 381) : **`reveil_k_m`**, le réveil pour un compteur à marque k quelconque et une liste
  figée à marque fondue `1^(3m+1)` quelconque, pour les 8 cas réguliers (c, g), toute liste du compteur (relation
  `coll`), toute liste figée ayant un passage ; corollaires `reveil_k`, `reveil_m`, `reveil_1111`,
  `reveil_general_retrouve` (l'ancien énoncé est le cas k = 1, m = 2).
- **Loi D_m** (banc `bb6/collision/reveils/`, 150 cas par famille) : contre une marque fondue `1^(3m+1)`, la couche
  est la couche régulière dont le dernier `110` avant le `11` final est répété m - 1 fois. Ajoutée à la grammaire des
  murs (`inv.REV`, Opus). Un réveil à marque k laisse la pièce `mur_k (k - 1)` puis la couche ordinaire : déjà dans
  la grammaire.
- **Cas irréguliers** (banc) : c = 7 trou pair et c = 2 trou 1 = absorption (1 à 4 retours, comme F7) puis réveil
  régulier contre la liste restante, à marque `1111` le plus souvent (loi D_1). Non prouvés de bout en bout : la phase
  d'absorption (F7 pour c = 7 et c = 2) reste au banc.
- **Correction (contrôle Opus)** : Fable annonçait que la couche hors grammaire de la graine 82 est une couche D_1.
  Ce n'est pas confirmé : la gauche complète au moment du détour est `1^192 0 11 0 11 0 1^11 0 11 0 11 0 11 0 111`,
  **sans aucun `0 0`**, donc ce n'est pas une couche de réveil ; le banc la refuse encore avec la loi D_m (3 337
  détours, une configuration). La tête est alors devant `1^7 0 1^9 0 0 1^6 ...` : une étape du cas irrégulier
  c = 7, trou pair, à décrire.

### 7.10 Séance Fable 3 : le budget (11 décembre 2026 ; contrôles Opus)

- Fait établi (banc de la nuit, `bb6/invariant/resultats/banc-budget.md`) : dans la réalité, p < 5 est fréquent
  (122 réveils sur 226) ; ces niveaux meurent par une fin de niveau (`[0]`, `[1; 0]`, `[2; 0; 1; 1]` après un
  passage), jamais recouverts par une autre couche.
- **Prouvé** (`BudgetPetit.v`, 21 énoncés ; recompilation Opus : 397 « Closed » sur 397, aucun `Admitted`) : le fond
  exact sous un mur neuf sans pièce marquée ; mort par `[0]` : le fond est **littéralement un retour PM**, sans
  jonction ; mort par bloc vide avec p >= 1 : premier pas de jonction servi devant une liste gelée ; mort par
  `[1; 0]` : 3p + 6 zéros devant le vestige `1^6 0 1^7` (F8). Pour c = 6.
- **Règle de budget proposée** (à la place de « au moins 5 pièces `111` au-dessus de toute couche recouverte ») :
  une couche n'a besoin de p >= 5 que si elle est **recouverte par une collision** ; une couche consommée par la
  plongée de son propre compteur (mort par fin de niveau) n'a pas de condition. À coder dans la grammaire et le
  générateur (inv3.Histoire), puis à repasser au banc.
- **Reste ouvert** : F8 (vestige) est maintenant sur le chemin critique (62 vrais réveils) ; le réveil qui suit la
  jonction servie (trou 4 ou 5) ; `[0]` avec p >= 1 ; couches c = 7 et c = 2 ; c = 6 trou 2 ou 3 avec queue 0.

### 7.11 Séance Fable 4 : F8, la collision avec un vestige (11 décembre 2026 ; contrôles Opus)

- **Prouvé** (`VestigeF8.v`, 34 énoncés ; recompilation Opus : 431 « Closed » sur 431, aucun `Admitted`) : le vestige
  `1^(3a) 0 1^c'` est relu comme des chiffres (égalités de rubans pour un trou <= 3 ; règle A exacte puis relecture
  pour 4 à 7 zéros), les listes obtenues sont dans la famille, et le lien avec la mort d'un réveil par `[1, 0]` pour
  les trois décalages est fait (`reveil_p_10_vestige`). F8 n'est plus un cas « au banc seulement ».
- **Correction** : la loi à 4 zéros est `L ++ [j; a + 2]`, pas `L ++ [j; a]` (erreur de lecture d'Opus dans
  `f8-resume.md`, corrigée ; relevée par Fable sur les données brutes, confirmée par la preuve).
- **Reste** : n = 7 avec j = 0 et une liste finissant par 1 (jamais vu au banc) ; l'enchaînement de bout en bout
  (liste de remontée sans bloc vide, cas sur k').
