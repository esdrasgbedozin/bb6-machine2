"""Invariant global de la machine 2, version 3 : le couplage entre le contexte droit et l'histoire.

Idée (INVARIANT.md, section 7) : le ruban d'un retour au mur est l'empilement des niveaux morts. Chaque plongée
réécrit SUR PLACE le mur qu'elle mange (pièce par pièce : `111` -> `000`, `mur_k m` -> `0 1^(3m) 0 0`,
`mur_pont m` -> `0 1^(3m) 0 111`) et laisse le compteur mort sur place (marque fondue `1^7`, blocs, queue), puis
l'ancien contexte intact. Le contexte droit d'un compteur est donc la suite des images des murs mangés, du plus
récent au plus ancien, chacune suivie du reste de son compteur et des zéros que ce compteur avait devant lui.

Deux objets :
1. `classer_v3` : le prédicat (version 2 plus la grammaire stratifiée du contexte : dans une strate, les trous entre
   deux débris de pièces sont des multiples de 3, image des pièces `111` mangées) ;
2. `Histoire` : un générateur de configurations qui respecte le couplage, en construisant le ruban par une suite
   d'événements (passages, plongée et fond, réveil, Phi) au lieu de tirer compteur, mur et contexte indépendamment.
"""

import random
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inv import GAUCHE2, PS, PS0, SUF, bonne, coder, lire_compteur, echec_gauche  # noqa: E402
from inv import GAUCHE as GAUCHE0  # noqa: E402
from nfa import Expr  # noqa: E402

# ---------------------------------------------------------------- grammaire stratifiée du contexte droit

QUEUE = "(111111(111)*|1111111(111)*|11(111)*)"
ILOT = "(0(111)+00|0(111)+0111)"  # débris d'une pièce mur_k m ou mur_pont m (m >= 1), sur place
IMAGE = f"(000)* ({ILOT} (000)*)*"  # image sur place d'un mur de la grammaire MurK (pièces 111 et débris)
FIGE = f"1111(111)+ (0(111)*)* 0 {QUEUE}"  # reste_vide : marque fondue, blocs, queue
RQ = f"0(111)*0 {QUEUE}"  # reste_queue : fin de niveau [1, 0]
RJ = "(1111111|1111|11111(1)*)"  # restes de jonction (FondReel2.SortieJonction)
RESTE = f"({FIGE}|{RQ}|{RJ})"
# une strate : zéros libres (les zéros que le compteur mort avait devant lui), puis l'image du mur mangé, puis le reste
STRATE = f"0* {IMAGE} {RESTE}"
CONTEXTE3 = Expr(f"({STRATE})* 0* {IMAGE} 0*")

# Élargissement mécanique (Opus, 11 décembre 2026) : les étapes intermédiaires des collisions retouchent l'image
# (îlots déplacés, écarts qui ne sont plus des multiples de 3). Règle retenue : hors des restes de compteurs morts,
# toute suite de uns a une longueur multiple de 3, séparée par au moins un zéro ; les restes gardent leur forme exacte.
IMAGE_LARGE = "(0|0(111)+)*"
CONTEXTE3B = Expr(f"(0* {IMAGE_LARGE} {RESTE})* 0* {IMAGE_LARGE} 0*")
STRICT = False  # True : grammaire stratifiée stricte (CONTEXTE3) ; False : élargie (CONTEXTE3B)
# Ctx resserré, version 2 (12 décembre, décision d'Esdras) : après une queue morte 1^2 (suite de exactement deux uns),
# au moins deux zéros : motif interdit « 0 1 1 0 1 ». Version 1 (« 0 11 0 111 » puis 0 ou fin) : insuffisante
# (resultats/arbre-entree.md, section 5).
MOTIF_INTERDIT = False  # rendu à False le 12 décembre : la règle ne suffit pas (resultats/regle-11.md) ; le banc suit le Ctx Rocq
MOTIF = re.compile(r"01101")

_CTX = {}


def contexte3_ok(n, reste):
    if not reste:
        return True
    cle = (min(n, 48), tuple(tuple(x) for x in reste))
    r = _CTX.get(cle)
    if r is None:
        mot = "0" * min(n, 48) + coder(reste)
        r = (CONTEXTE3 if STRICT else CONTEXTE3B).accepte(mot) and not (MOTIF_INTERDIT and MOTIF.search(mot))
        if len(_CTX) > 200_000:
            _CTX.clear()
        _CTX[cle] = r
    return r


def classer_v3(gauche, droite):
    """Version 3 : compteur lisible (PS0, n >= 4), mur dans la grammaire avec budget (GAUCHE2), contexte stratifié."""
    lectures = lire_compteur(droite)
    if not lectures:
        return False, "compteur illisible", droite[:2]
    bonnes = [x for x in lectures if bonne(x)]
    if not bonnes:
        pm = [x for x in lectures if (x[2] is None or PS0(x[1]))]
        return False, ("moins de 4 zéros" if pm else "liste hors PS0"), ""
    mot = coder(gauche)
    if not GAUCHE2.accepte(mot):
        return (
            False,
            (
                "budget des murs (forme correcte)"
                if GAUCHE0.accepte(mot)
                else "mur hors grammaire"
            ),
            echec_gauche(gauche),
        )
    k, L, c, j, n, reste = bonnes[0]
    if n is not None and not contexte3_ok(n, reste):
        return (
            False,
            "contexte droit hors grammaire v3",
            " ".join(f"{s}^{x}" for s, x in reste[:16]),
        )
    return True, bonnes[0]


# ---------------------------------------------------------------- générateur par histoire


def rstack(L):
    return "".join("1" + "110" * v for v in L)


def blocks(L):
    return "".join("0" + "1" * (3 * x) for x in L)


def image(pieces):
    """Image sur place d'un mur (liste de pièces, chaînes) mangé par une plongée (PlongeeK.debris)."""
    out = []
    for p in pieces:
        if p == "111":
            out.append("000")
        elif p.endswith("1110"):  # mur_pont m : 1 (110)^m 1110
            m = (len(p) - 4) // 3
            out.append("0" + "1" * (3 * m) + "0111")
        else:  # mur_k m : 1 (110)^m 11
            m = (len(p) - 3) // 3
            out.append("0" + "1" * (3 * m) + "00")
    return "".join(out)


def liste_ps(rng, lmax, zero=True, ps0=True, tete_vide=False):
    while True:
        L = [
            rng.choice([1, 1, 2, 2, 2, 3, 4] + ([0, 0] if zero else []))
            for _ in range(rng.randint(1, lmax))
        ]
        if tete_vide or (rng.random() < 0.1 and ps0):
            L = [0] + L
        if PS0(L) if ps0 else PS(L):
            return L


class Histoire:
    """Un ruban construit par son histoire.

    gauche = murs[0] couches[0] murs[1] ... couches[m-1] murs[m] ; chaque mur est une liste de pièces (chaînes) ;
    chaque couche est la chaîne `00 rstack(L') 1 (110)^j SUF(c, g)` (le `111` posé par le passage de collision est
    rangé dans le mur du dessous, le `11` final de SUF est le début du mur neuf : il est rangé dans le mur du dessus).
    compteur = (k, L, c, j) ; n zéros ; R = contexte droit (chaîne)."""

    def __init__(self, rng, profil="budget"):
        self.rng = rng
        self.profil = profil
        # profil « echelle » (11 décembre) : mur de base de 1 500 à 3 000 pièces 111, plus proche des vrais murs de base
        # (de l'ordre de 5 x 10^8 uns) que les 73 à 90 pièces du profil « budget »
        p0 = (rng.randint(1500, 3000) if profil in ("echelle", "sansphi") else rng.randint(73, 90) if profil == "budget"
              else rng.randint(2, 40))
        self.murs = [["111"] * p0]
        self.couches = []
        self.compteur = (1, liste_ps(rng, 7), rng.choice([6, 7, 2]), rng.randint(0, 3))
        self.n = rng.randint(6, 60)
        self.R = ""
        self.journal = ["départ"]

    # --- lectures
    def gauche(self):
        s = ""
        for i, mur in enumerate(self.murs):
            s += "".join(mur)
            if i < len(self.couches):
                s += self.couches[i]
        return s

    def droite(self):
        k, L, c, j = self.compteur
        corps = (
            "1" * (3 * k + 1)
            + blocks(L)
            + ("" if c is None else "0" + "1" * (c + 3 * j))
        )
        return corps + "0" * self.n + self.R

    def corps_long(self):
        k, L, c, j = self.compteur
        return (
            3 * k + 1 + sum(3 * x + 1 for x in L) + (0 if c is None else 1 + c + 3 * j)
        )

    # --- événements
    def piece(self):
        r = self.rng.random()
        m = self.rng.randint(0, 3)
        if r < 0.8:
            return "111"
        if r < 0.92:
            return "1" + "110" * m + "11"
        return "1" + "110" * m + "1110"

    def passages(self, p):
        """p passages ordinaires : p pièces de plus sur le mur du haut, 3 zéros de moins par passage (le corps du
        compteur varie un peu : retenues, E1)."""
        k, L, c, j = self.compteur
        if c is None:
            # jonction (F5) : le compteur de remontée à queue vide devient un compteur PM
            c, j = 6, 0
        for _ in range(p):
            if self.n < 7:
                return False
            self.murs[-1].append(self.piece())
            self.n -= 3
        if True:
            self.compteur = (
                k,
                liste_ps(self.rng, max(1, len(L))),
                c,
                self.rng.randint(0, 3),
            )
        self.journal.append(f"passages {p}")
        return True

    def reste_du_compteur(self):
        """Ce qu'une plongée laisse du compteur mort (reste_vide : marque fondue 1^7 ; ou reste_queue)."""
        k, L, c, j = self.compteur
        if c is None:
            c, j = 6, 0
        if self.rng.random() < 0.8:
            Y = [x for x in L[1:]] if L and L[0] == 0 else L
            return "1" * 7 + blocks(Y) + "0" + "1" * (c + 3 * j)
        return "0" + "1" * (3 * self.rng.randint(0, 3)) + "0" + "1" * (c + 3 * j)

    def plongee(self):
        """Fin de niveau : le compteur meurt, la plongée mange le mur du haut jusqu'à la couche (fond, F4/F6) ou
        jusqu'au ruban vide (Phi, F12)."""
        reste = self.reste_du_compteur()
        mur = self.murs.pop()
        img = image(mur)
        queue_droite = reste + "0" * self.n + self.R
        if self.couches:
            couche = self.couches.pop()
            # la couche `00 rstack(L') 1 (110)^j SUF` est consommée : le front s'arrête sur `00`, la liste gelée est
            # redéployée en blocs (même longueur que rstack), le reste de la couche et l'image du mur deviennent le
            # contexte du compteur de remontée (queue vide, marque 1)
            Lp = self._liste_de_couche(couche)
            zeros_couche = (
                len(couche) - 2 - len(rstack(Lp)) - 5
            )  # 00 -> 0 1111, puis le suffixe en zéros
            tout = "0" * max(0, zeros_couche) + img + queue_droite
            self.compteur = (1, Lp, None, 0)
            self.journal.append(f"plongée, fond sur la couche (liste {Lp})")
        else:
            # Phi : 48 cases de plus à gauche, mur plein de 165, liste fixe (Phi.phi) ; l'image du mur de base
            # et le reste sont au-delà
            avance = (
                165
                - 48
                + 1
                + 4
                + sum(3 * x + 1 for x in [2, 2, 1, 1, 3, 4, 2, 1, 3, 2])
                + 1
                + 7
                + 18
            )
            tout = (img + queue_droite)[avance:] if len(img) >= avance else ""
            self.murs = [["111"] * 55]
            self.compteur = (1, [2, 2, 1, 1, 3, 4, 2, 1, 3, 2], 7, 6)
            self.journal.append("plongée, Phi")
        z = len(tout) - len(tout.lstrip("0"))
        self.n, self.R = z, tout[z:]
        return True

    def _liste_de_couche(self, couche):
        return self._couche_listes.get(couche, [1])

    _couche_listes = {}

    def reveil(self, g):
        """Collision du compteur avec une liste figée en tête de R (F22, cas régulier (c, g)) : le compteur est gelé
        dans une couche de réveil sur son mur ; la liste figée repart sur un mur neuf `11` avec l'ancien contexte."""
        k, L, c, j = self.compteur
        if c is None or k != 1:
            return False
        cle = f"{c},{g}"
        if cle not in SUF:
            return False
        if not self.R.startswith("1111111"):
            return False
        # lire le reste figé en tête de R : 1^7 blocs 0 queue
        i = 7
        F = []
        s = self.R
        while i < len(s) and s[i] == "0":
            j0 = i + 1
            while j0 < len(s) and s[j0] == "1":
                j0 += 1
            x = j0 - i - 1
            if x % 3 == 0 and j0 < len(s) and s[j0] == "0":
                F.append(x // 3)
                i = j0
                continue
            # la queue
            cF = {0: 6, 1: 7, 2: 2}[x % 3]
            i = j0
            break
        else:
            return False
        suite = s[i:]
        z = len(suite) - len(suite.lstrip("0"))
        couche = "00" + rstack(L) + "1" + "110" * j + SUF[cle]
        self.murs[-1].append("111")
        self.couches.append(couche[:-2])
        Histoire._couche_listes[couche[:-2]] = L
        self.murs.append(["11"])
        Fp = [x for x in F if True] or [1]
        if not PS0(Fp):
            Fp = liste_ps(self.rng, 5)
        self.compteur = (1, Fp, cF, 0)
        self.n, self.R = z, suite[z:]
        self.journal.append(
            f"réveil ({c}, {g}) : couche {len(self.couches)}, liste réveillée {Fp}"
        )
        return True

    def absorption(self):
        """Collision avec un débris en tête de R (reliquat 1^(3m), F7) : lu comme des chiffres (c = 6 : j + 2 puis
        des blocs vides), le débris disparaît du contexte."""
        k, L, c, j = self.compteur
        if c is None or not self.R.startswith("1"):
            return False
        x = len(self.R) - len(self.R.lstrip("1"))
        if x % 3 != 0:
            return False
        g = self.rng.randint(0, 3)
        L2 = L + [j + 2] + [0] * max(0, g - 1)
        if not PS0(L2):
            L2 = L + [j + 2]
        suite = self.R[x:]
        z = len(suite) - len(suite.lstrip("0"))
        self.compteur = (1, L2, c, 0)
        self.n, self.R = z, suite[z:]
        self.journal.append(f"absorption d'un reliquat 1^{x}")
        return True

    def evenement(self):
        """Un événement tiré au hasard, cohérent avec l'état (ce que ferait la machine, en gros)."""
        r = self.rng.random()
        if (
            self.profil in ("budget", "echelle", "sansphi")
            and self.journal[-1].startswith("réveil")
            and self.n >= 7
        ):
            # budget observé dans la réalité : une liste réveillée fait au moins 5 passages avant tout autre événement
            return self.passages(
                self.rng.randint(5, max(5, min(12, (self.n - 4) // 3)))
            )
        if self.n >= 7 and r < 0.5:
            return self.passages(self.rng.randint(1, min(12, (self.n - 4) // 3 or 1)))
        if r < 0.75:
            if self.profil == "sansphi" and not self.couches:
                # profil « sansphi » (11 décembre) : pas de Phi synthétique dans l'histoire générée ; la vraie machine
                # fera ses propres Phi pendant les chaînes
                return self.passages(1) if self.n >= 7 else False
            return self.plongee()
        if self.R.startswith("1111111"):
            return self.reveil(self.rng.choice([0, 1, 2, 3]))
        if self.R.startswith("1"):
            return self.absorption()
        if self.profil == "sansphi" and not self.couches:
            return False
        return self.plongee()

    def valide(self):
        g = self.gauche()
        d = self.droite()
        if not g or self.n < 4:
            return False
        ok = classer_v3(suites(g), suites(d))
        return ok[0]


def suites(mot):
    out = []
    for ch in mot:
        s = int(ch)
        if out and out[-1][0] == s:
            out[-1][1] += 1
        else:
            out.append([s, 1])
    return out


def generer_v3(rng, profil="budget", evenements=None):
    """Une configuration couplée : une histoire de quelques événements, puis le ruban (gauche, droite) s'il est dans
    l'invariant v3 (sinon on recommence). Renvoie (gauche, droite, journal)."""
    for _ in range(200):
        h = Histoire(rng, profil)
        ne = evenements if evenements is not None else rng.randint(1, 8)
        for _ in range(ne):
            h.evenement()
        if h.n >= 4 and h.valide():
            return h.gauche(), h.droite(), h.journal
    h = Histoire(rng, profil)
    return h.gauche(), h.droite(), h.journal
