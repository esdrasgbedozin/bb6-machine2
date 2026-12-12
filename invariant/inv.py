"""Machine 2 : l'invariant global (version 0), comme analyseur exact des configurations au retour au mur.

Une configuration « au retour » : état A, tête sur un 0, à droite une marque 1^(3k+1) (k >= 1). Elle est dans
l'invariant quand (voir INVARIANT.md) :
- GAUCHE (du bord gauche du ruban à la tête) est dans la grammaire des murs : des pièces `MurK` posées sur le ruban
  vide, et des couches de réveil (`ReveilGeneral.mur_reveil`) posées sur des murs ;
- DROITE se lit : marque 1^(3k+1), liste L dans PS0 (`PM.v`, `FermetureK.v`), queue 0 1^(c + 3j) avec c dans
  {6, 7, 2}, puis n >= 4 zéros (ou le ruban vide), puis un contexte droit R.
Le contexte droit n'est pas contraint dans cette version (il est seulement décrit, voir `segments_droite`).

Les rubans sont des listes de suites [symbole, longueur] (longueurs entières quelconques). Pour l'analyse des murs,
une suite longue (plus de LONG cases) est raccourcie à 270 cases plus son reste modulo 3 : la grammaire ne lit une
longue suite de uns que par groupes de trois (pièces `111`), donc seule la longueur modulo 3 compte.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from nfa import Expr  # noqa: E402

LONG = 300

# ---------------------------------------------------------------- familles de listes (PM.v)


def PS(L):
    L = list(L)
    if len(L) >= 3 and L[-2:] == [0, 0] and L[-3] >= 2 and all(x >= 1 for x in L[:-3]):
        return True
    if 0 not in L:
        return True
    i = L.index(0)
    if i == 0:
        return False
    return PS(L[i + 1:])


def PS0(L):
    L = list(L)
    return PS(L) or (len(L) >= 1 and L[0] == 0 and PS(L[1:]))


# ---------------------------------------------------------------- grammaire des murs (gauche, lue de gauche à droite)

T3 = "111"
DIG = "1(110)*"
PIECE = f"({T3}|1(110)*11|1(110)*1110)"
# suffixes de debris_reveil (ReveilGeneral.v) après « 1 (110)^* », un par cas régulier (c, g)
SUF = {
    "6,0": "11",
    "6,1": "111011",
    "6,2": "1110111011011",
    "6,3": "11101110111011",
    "7,1": "0111011",
    "7,3": "111011100111011",
    "2,2": "111111011",
    "2,3": "1111111011",
}
# Loi D_m (ReveilIrregulier.debris_reveil_m, séance Fable du 11 décembre) : contre une liste figée à marque fondue
# 1^(3m+1), le suffixe est le suffixe régulier dont le dernier « 110 » avant le « 11 » final est répété m - 1 fois
# (m = 1 : retiré). On admet donc « (110)* » à cette place.
def _suffixe_m(s):
    if s.endswith("11011"):
        return s[:-5] + "(110)*11"
    return s


REV = f"00 ({DIG})* 1(110)* ({'|'.join(_suffixe_m(s) for s in SUF.values())})"
GAUCHE = Expr(f"{PIECE}* ({REV} {PIECE}*)*")


def coder(suites):
    """Suites [(s, n)] en mot sur {0, 1} ; une suite de plus de LONG cases est raccourcie à 270 + (n - 270) mod 3
    (assez pour les seuils de budget, 219 uns au plus)."""
    return "".join(str(s) * (n if n <= LONG else 270 + (n - 270) % 3) for s, n in suites)


def gauche_ok(gauche):
    """gauche : suites du bord gauche vers la tête (le ruban vide est à gauche)."""
    mot = coder(gauche)
    return GAUCHE.accepte(mot), mot


def echec_gauche(gauche):
    """Position (en cases depuis la tête) où la lecture de la gauche échoue, et le voisinage."""
    mot = coder(gauche)
    lp, i = GAUCHE.plus_long_prefixe(mot)
    return len(mot) - i, mot[max(0, i - 40): i + 40]


# ---------------------------------------------------------------- compteur (droite, lue depuis la tête)


def lire_compteur(droite):
    """droite : suites lues depuis la case qui suit la tête (la tête est sur un 0). Renvoie la liste des lectures
    possibles (k, L, c, j, n, reste), n = None pour le ruban vide ; reste = suites après les n zéros."""
    if not droite or droite[0][0] != 1 or droite[0][1] % 3 != 1 or droite[0][1] < 4:
        return []
    k = (droite[0][1] - 1) // 3
    paires = []  # (z, x) : z zéros puis x uns
    i = 1
    while i + 1 < len(droite):
        paires.append((droite[i][1], droite[i + 1][1]))
        i += 2
    lectures = []
    L = []
    # lecture « queue vide » (compteur de remontée, carte F5) : la marque seule puis des zéros
    if not paires:
        lectures.append((k, [], None, 0, None, []))
    elif paires[0][0] >= 2:
        lectures.append((k, [], None, 0, paires[0][0], droite[2:]))
    for t, (z, x) in enumerate(paires):
        if z > 3:
            break  # au plus deux blocs vides de suite dans une liste (PS) : au-delà, la liste est finie
        # la paire t comme queue : z - 1 blocs vides en fin de liste, puis la queue
        m = x
        c = {0: 6, 1: 7, 2: 2}[m % 3]
        if m >= c:
            j = (m - c) // 3
            Lt = L + [0] * (z - 1)
            if t + 1 < len(paires):
                n = paires[t + 1][0]
                reste = droite[1 + 2 * (t + 1) + 1:]
            else:
                n, reste = None, []
            lectures.append((k, Lt, c, j, n, reste))
        if x % 3 != 0:
            break
        L = L + [0] * (z - 1) + [x // 3]
        # lecture « queue vide » : toute la liste en blocs, puis au moins deux zéros (ou le ruban vide)
        if t + 1 >= len(paires):
            lectures.append((k, L, None, 0, None, []))
        elif paires[t + 1][0] >= 2:
            lectures.append((k, L, None, 0, paires[t + 1][0], droite[1 + 2 * (t + 1) + 1:]))
    return lectures


def bonne(x):
    """Lecture admise par l'invariant : liste dans PS0 avec une queue de décalage 6, 7 ou 2, ou compteur de
    remontée à queue vide (marque 1, liste quelconque : liste gelée redéployée) ; au moins 4 zéros ensuite."""
    k, L, c, j, n, _ = x
    if n is not None and n < 4:
        return False
    if c is None:
        return k == 1
    return PS0(L)


def classer(gauche, droite):
    """Dans l'invariant ? Renvoie (True, lecture) ou (False, motif de sortie, détail)."""
    lectures = lire_compteur(droite)
    if not lectures:
        return False, "marque", droite[:2]
    bonnes = [x for x in lectures if bonne(x)]
    if not bonnes:
        pm = [x for x in lectures if PS0(x[1])]
        if pm:
            return False, "moins de 4 zéros (collision)", pm[0][:5]
        return False, "liste hors PS0", [x[:4] for x in lectures[:2]]
    ok, _ = gauche_ok(gauche)
    if not ok:
        return False, "mur hors grammaire", echec_gauche(gauche)
    return True, bonnes[0]


# ================================================================ version 1 (resserrée) : contexte droit et budget

# Contexte droit : ce que laisse une plongée (FondReel.DebutPlongee), répété : des débris de pièces
# (PlongeeK.debris : 000, 0 1^(3m) 0 0, 0 1^(3m) 0 111), puis le reste du compteur mort (reste_vide : liste figée
# 1^(3k+1) blocs queue, k >= 2 ; reste_queue : 0 1^(3j) 0 queue), puis le contexte de ce compteur.
DEB = "(000|0(111)*00|0(111)*0111)"
QUEUE = "(111111(111)*|1111111(111)*|11(111)*)"
FIGE = f"1111(111)+ (0(111)*)* 0 {QUEUE}"
RQ = f"0(111)*0 {QUEUE}"
# restes d'une plongée de jonction (FondReel2.SortieJonction) : 1^7 ; 1111 0 ; 1111 1^(m+1)
RJ = "(1111111|1111|11111(1)*)"
CONTEXTE = Expr(f"(0* {DEB}* ({FIGE}|{RQ}|{RJ}))* 0* {DEB}* 0*")

# Budget dans la grammaire des murs (Budget.v) : une couche de réveil recouverte par une autre a au-dessus d'elle au
# moins 5 pièces 111 (p >= 5 passages ordinaires depuis le réveil : 3p + 2 zéros au fond) ; dès qu'une couche existe,
# le mur de base commence par au moins 73 pièces 111 (219 uns : Budget.phi_219). La couche du haut et, sans couche,
# le mur de base sont ceux du niveau en cours : pas de contrainte (ils grandissent encore).
GAUCHE1 = Expr(f"{PIECE}* | (111){{73}} {PIECE}* ({REV} (111){{5}} {PIECE}*)* {REV} {PIECE}*".replace("(111){73}", "111" * 73).replace("(111){5}", "111" * 5))


_CTX = {}


# Variante : seulement la règle des couches recouvertes (au moins 5 pièces 111 au-dessus), sans seuil sur le mur de base.
GAUCHE2 = Expr(f"{PIECE}* ({REV} (111){{5}} {PIECE}*)* ({REV} {PIECE}*)?".replace("(111){5}", "111" * 5))


def contexte_ok(n, reste):
    """Le contexte droit (les n zéros puis le reste) est-il dans la grammaire ? (mémoire des réponses)"""
    if not reste:
        return True
    cle = (min(n, 48), tuple(tuple(x) for x in reste))
    r = _CTX.get(cle)
    if r is None:
        r = CONTEXTE.accepte("0" * min(n, 48) + coder(reste))
        if len(_CTX) > 200_000:
            _CTX.clear()
        _CTX[cle] = r
    return r


def classer_v1(gauche, droite):
    """Version resserrée : comme classer, plus le contexte droit dans la grammaire et le budget des murs figés."""
    r = classer(gauche, droite)
    if not r[0]:
        return r
    k, L, c, j, n, reste = r[1]
    if n is not None and not contexte_ok(n, reste):
        return False, "contexte droit hors grammaire", " ".join(f"{s}^{x}" for s, x in reste[:16])
    if not GAUCHE1.accepte(coder(gauche)):
        return False, "budget des murs", ""
    return True, r[1]
