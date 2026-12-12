"""Machine 2 : simulateur hybride exact, « le mur comme un nombre ».

Le ruban est une fermeture éclair de suites (symbole, longueur) avec des longueurs en entiers
Python (aussi grandes que l'on veut) : pile gauche, case sous la tête, pile droite (le haut de
chaque pile est la suite la plus proche de la tête). Trois façons d'avancer, toutes exactes :

1. pas à pas (la vraie table de transitions) ;
2. saut de cycle : si l'état local se répète à l'identique au bout de T pas (mêmes suites proches,
   aux longueurs près pour les suites longues), décalé, on applique m répétitions d'un coup (par
   exemple la plongée qui mange le mur à 3 pas par case). Conditions : la tête n'a touché que les
   K suites du haut de chaque pile, et seules des suites de longueur >= CAP ont changé ;
3. règles du compteur (bb6/regles2.py, accélérées par la macro G de bb6/niveaux/accelere.py) à un
   retour au mur en état A, quand le mur fait au moins 100 uns, que la liste est dans la notation
   et que l'obstacle suivant à droite (premier 1 après un trou d'au moins TROU zéros, ou le bord
   droit visité pendant une plongée) est assez loin : la queue avance d'au plus 4 cases par passage
   (calcul des longueurs des règles), on garde MARGE cases d'avance. Le mur n'est jamais relu
   pendant les règles (preuve Rocq des règles A, B, C ; banc pour E1, E2).

Plongées : comme bb6/c/ruban2 (tête à plus de 10 000 cases à gauche du bord droit visité :
début ; revenue à moins de 100 : fin). Les sauts sont limités pour ne jamais franchir un seuil ni
un pas cible : ces instants sont donc exacts.

Usage : python3 bb6/hybride2.py PAS_CIBLE SORTIE [PAS_CIBLE SORTIE ...]
(part du ruban vide ; écrit le ruban, au format de bb6/c/ruban2, à chaque pas cible)."""

import sys
from collections import deque
from pathlib import Path

ICI = Path(__file__).resolve().parent
sys.path.insert(0, str(ICI))
sys.path.insert(0, str(ICI / "niveaux"))
from liste2 import TABLE  # noqa: E402
from regles2 import cout_decale, predire  # noqa: E402
from accelere import G, SansRegle, retenue_sort  # noqa: E402

K, CAP, FENETRE = 3, 64, 60
TROU, MARGE, MIN_PASSAGES = 30, 100, 20
SEUIL_DEBUT, SEUIL_FIN = 10_000, 100


def avancer2(Z, j, r, extra, nmax, smax):
    """Comme accelere.avancer, avec deux budgets stricts : au plus nmax passages et au plus smax
    pas (jamais dépassés). Renvoie (Z', j', n, coût, fini)."""
    Z, n, cout = tuple(Z), 0, 0
    while True:
        if retenue_sort(Z):
            return Z, j, n, cout, True
        e = Z.index(0) if 0 in Z else len(Z)
        if 0 in Z and e >= 3:
            prefixe = Z[: e - 2]
            extra2 = extra + 6 * len(prefixe) + 18 * sum(prefixe)
            Z2, j2, n2, c2 = G(Z[e - 2 :], j, r)
            total = c2 + n2 * extra2
            if n + n2 <= nmax and cout + total <= smax:
                Z, j, n, cout = prefixe + Z2, j2, n + n2, cout + total
            else:
                Z2, j2, n2, c2, fini = avancer2(
                    Z[e - 2 :], j, r, extra2, nmax - n, smax - cout
                )
                Z, j, n, cout = prefixe + Z2, j2, n + n2, cout + c2
                if not fini:
                    return Z, j, n, cout, False
        else:
            c = cout_decale(list(Z), j, r)
            _, L2, j2 = predire(list(Z), j)
            if c is None or L2 is None:
                raise SansRegle("passage direct")
            if n + 1 > nmax or cout + c + extra > smax:
                return Z, j, n, cout, False
            Z, j, n, cout = tuple(L2), j2, n + 1, cout + c + extra


def regles(k0, L, j, r, nmax, smax):
    """Avance par les règles (E1, E2 compris) d'au plus nmax passages et smax pas. Renvoie
    (k0, L, j, passages, coût, avance de la tête, positions relatives h des E2)."""
    L, n, cout, avance, e2 = tuple(L), 0, 0, 0, []
    while True:
        if k0 == 1 and len(L) >= 3 and L[:3] == (1, 0, 1):
            if n + 1 > nmax or cout + 33 > smax:
                break
            k0, L, n, cout, avance = 3, L[3:], n + 1, cout + 33, avance + 3
        elif k0 == 3:
            Z, jj, total = L, j, 0
            try:
                for _ in range(34):
                    c = cout_decale(list(Z), jj, r)
                    _, L2, j2 = predire(list(Z), jj)
                    if c is None or L2 is None:
                        raise SansRegle("E2")
                    Z, jj, total = tuple(L2), j2, total + c
            except SansRegle:
                break
            if n + 34 > nmax or cout + 6 + total > smax:
                break
            e2.append(avance)
            L, j, k0, n, cout, avance = Z, jj, 1, n + 34, cout + 6 + total, avance + 108
        else:
            try:
                Z, jj, n2, c2, fini = avancer2(L, j, r, 0, nmax - n, smax - cout)
            except SansRegle:
                break
            L, j, n, cout, avance = Z, jj, n + n2, cout + c2, avance + 3 * n2
            if not fini or n2 == 0:
                break
            if not (k0 == 1 and len(L) >= 3 and L[:3] == (1, 0, 1)):
                break
    return k0, list(L), j, n, cout, avance, e2


class Machine:
    def __init__(self):
        self.gauche, self.droite = (
            [],
            [],
        )  # listes de [symbole, longueur], haut = fin de liste
        self.cur, self.etat, self.t, self.pas = 0, 0, 0, 0
        self.d = self.g = 0
        self.plongee, self.profond = False, 0
        self.evenements = []
        self.hist = (
            deque()
        )  # (signature, pas, t, longueurs gauche, longueurs droite, prof. g, prof. d)
        self.index = {}
        self.stats = {
            "pas à pas": 0,
            "sauts de cycle": 0,
            "pas sautés (cycles)": 0,
            "accélérations par règles": 0,
            "pas par règles": 0,
        }

    # --- ruban ---------------------------------------------------------------------------
    @staticmethod
    def pousser(pile, s, n=1):
        if n <= 0:
            return
        if pile and pile[-1][0] == s:
            pile[-1][1] += n
        else:
            pile.append([s, n])

    @staticmethod
    def tirer(pile):
        if not pile:
            return 0
        s = pile[-1][0]
        pile[-1][1] -= 1
        if pile[-1][1] == 0:
            pile.pop()
        return s

    def evenement_seuils(self):
        if not self.plongee and self.d - self.t > SEUIL_DEBUT:
            self.plongee, self.profond = True, self.t
            self.evenements.append(("plongée : début", self.pas, self.t))
        elif self.plongee:
            self.profond = min(self.profond, self.t)
            if self.d - self.t < SEUIL_FIN:
                self.plongee = False
                self.evenements.append(("plongée : fin", self.pas, self.profond))

    def pas_exact(self):
        tr = TABLE[2 * self.etat + self.cur]
        if tr is None:
            raise RuntimeError(f"arrêt au pas {self.pas + 1}")
        ec, dp, su = tr
        if dp == 1:
            self.pousser(self.gauche, ec)
            self.cur = self.tirer(self.droite)
        else:
            self.pousser(self.droite, ec)
            self.cur = self.tirer(self.gauche)
        self.etat, self.t, self.pas = su, self.t + dp, self.pas + 1
        self.d, self.g = max(self.d, self.t), min(self.g, self.t)
        self.stats["pas à pas"] += 1
        self.evenement_seuils()
        return dp

    # --- saut de cycle -------------------------------------------------------------------
    def signature(self):
        hg = tuple((s, min(n, CAP)) for s, n in self.gauche[-K:])
        hd = tuple((s, min(n, CAP)) for s, n in self.droite[-K:])
        return (self.etat, self.cur, len(self.gauche) > K, len(self.droite) > K, hg, hd)

    def oublier(self):
        self.hist.clear()
        self.index.clear()

    def noter(self):
        sig = self.signature()
        entree = (
            sig,
            self.pas,
            self.t,
            [n for _, n in self.gauche[-K:]],
            [n for _, n in self.droite[-K:]],
            len(self.gauche),
            len(self.droite),
        )
        self.hist.append(entree)
        if len(self.hist) > FENETRE:
            vieux = self.hist.popleft()
            if self.index.get(vieux[0]) is vieux:
                del self.index[vieux[0]]
        ancien = self.index.get(sig)
        self.index[sig] = entree
        return ancien

    def essayer_cycle(self, ancien, pas_cible):
        sig, p0, t0, lg0, ld0, pg0, pd0 = ancien
        if pg0 != len(self.gauche) or pd0 != len(self.droite):
            return False
        lg1 = [n for _, n in self.gauche[-K:]]
        ld1 = [n for _, n in self.droite[-K:]]
        if len(lg1) != len(lg0) or len(ld1) != len(ld0):
            return False
        # la tête n'a touché que les K suites du haut : profondeur jamais descendue en dessous
        fen = [h for h in self.hist if h[1] >= p0]
        if (
            min(h[5] for h in fen) < len(self.gauche) - K + 1
            or min(h[6] for h in fen) < len(self.droite) - K + 1
        ):
            return False
        dg = [b - a for a, b in zip(lg0, lg1)]
        dd = [b - a for a, b in zip(ld0, ld1)]
        for delta, a, b in list(zip(dg, lg0, lg1)) + list(zip(dd, ld0, ld1)):
            if delta and (a < CAP or b < CAP):
                return False
        if not any(dg) and not any(dd):
            return False  # vrai cycle sans décalage : la machine ne s'arrêterait jamais (à signaler)
        T, dh = self.pas - p0, self.t - t0
        bornes = [
            (n - CAP) // -delta
            for delta, n in list(zip(dg, lg1)) + list(zip(dd, ld1))
            if delta < 0
        ]
        if not bornes:
            return False
        m = min(bornes)
        m = min(m, (pas_cible - self.pas) // T)
        if not self.plongee and dh < 0:
            m = min(m, max(0, (self.t - (self.d - SEUIL_DEBUT) - CAP) // -dh))
        if self.plongee and dh > 0:
            m = min(m, max(0, ((self.d - SEUIL_FIN) - self.t - CAP) // dh))
        if dh > 0:
            m = (
                min(m, max(0, (self.d - self.t - CAP) // dh))
                if self.d - self.t > CAP
                else 0
            )
        if m <= 0:
            return False
        rel = [h[2] - self.t for h in fen]
        for i, delta in enumerate(dg):
            self.gauche[len(self.gauche) - len(dg) + i][1] += m * delta
        for i, delta in enumerate(dd):
            self.droite[len(self.droite) - len(dd) + i][1] += m * delta
        self.pas += m * T
        self.t += m * dh
        self.d = max(self.d, self.t + max(rel))
        self.g = min(self.g, self.t + min(rel))
        if self.plongee:
            self.profond = min(self.profond, self.t + min(rel))
        self.stats["sauts de cycle"] += 1
        self.stats["pas sautés (cycles)"] += m * T
        self.oublier()
        return True

    # --- règles du compteur ---------------------------------------------------------------
    def lire_liste(self):
        """Au retour au mur : (k0, L, j, r, cases de la liste, nombre de suites, trou ou None)."""
        if (
            self.etat != 0
            or self.cur != 0
            or not self.gauche
            or self.gauche[-1][0] != 1
            or self.gauche[-1][1] < 100
        ):
            return None
        pile = self.droite
        i = len(pile) - 1
        if i < 0 or pile[i][0] != 1 or pile[i][1] not in (4, 10):
            return None
        k0 = (pile[i][1] - 1) // 3
        uns = []  # longueurs des suites de 1 après la marque, avec les vides
        cases = pile[i][1]
        i -= 1
        trou = None
        while i >= 0:
            s, n = pile[i]
            if s != 0:
                return None
            if n >= TROU or i == 0:
                trou = n if i > 0 else None
                break
            if i - 1 < 0:
                return None
            uns.extend([0] * (n - 1))
            uns.append(pile[i - 1][1])
            cases += n + pile[i - 1][1]
            i -= 2
        if not uns:
            return None
        queue = uns[-1]
        if any(x % 3 for x in uns[:-1]):
            return None
        if queue % 3 == 2:  # queue 1^(2 + 3j), vue dans les remontées : décalage r = -4
            j, r = (queue - 2) // 3, -4
        elif queue >= 6:
            j, r = (queue - 6) // 3, (queue - 6) % 3
        else:
            return None
        return (
            k0,
            [x // 3 for x in uns[:-1]],
            j,
            r,
            cases,
            len(pile) - 1 - i,
            trou,
        )

    def accelerer(self, pas_cible):
        lu = self.lire_liste()
        if lu is None:
            return False
        k0, L, j, r, cases, nb_suites, trou = lu
        fin_queue = self.t + cases
        obstacle = fin_queue + 1 + trou if trou is not None else None
        if self.plongee:
            obstacle = (
                min(obstacle, self.d - SEUIL_FIN)
                if obstacle is not None
                else self.d - SEUIL_FIN
            )
        if obstacle is None:
            nmax = 10**100000  # sans obstacle : pas de borne pratique (une borne de 10^40 bloquait le niveau 6)
        else:
            nmax = (obstacle - fin_queue - MARGE) // 4
        if nmax < MIN_PASSAGES:
            return False
        k1, L1, j1, n, cout, avance, e2 = regles(
            k0, L, j, r, nmax, pas_cible - self.pas
        )
        if n == 0:
            return False
        # ruban : on retire l'ancienne liste (et le trou), on écrit le mur gagné, la nouvelle liste
        del self.droite[len(self.droite) - nb_suites - (1 if trou is not None else 0) :]
        t0 = self.t
        zeros = sorted({t0 + h + 3 for h in e2} | {t0 + h + 6 for h in e2})
        x = t0
        for z in zeros:
            self.pousser(self.gauche, 1, z - x)
            self.pousser(self.gauche, 0, 1)
            x = z + 1
        self.t = t0 + avance
        self.pousser(self.gauche, 1, self.t - x)
        nouvelle = [(1, 3 * k1 + 1)]
        for b in L1:
            nouvelle += [(0, 1), (1, 3 * b)]
        nouvelle += [(0, 1), (1, 6 + 3 * j1 + r)]
        fin2 = self.t + sum(n for _, n in nouvelle)
        if trou is not None:
            self.pousser(self.droite, 0, obstacle_vrai(fin_queue, trou) - fin2 - 1)
        for s, nn in reversed(nouvelle):
            if nn:
                self.pousser(self.droite, s, nn)
        self.cur, self.etat = 0, 0
        self.pas += cout
        self.d = max(self.d, fin2)
        self.stats["accélérations par règles"] += 1
        self.stats["pas par règles"] += cout
        if self.plongee:
            self.profond = min(self.profond, self.t)
        self.oublier()
        return True

    # --- boucle -------------------------------------------------------------------------------
    def aller(self, pas_cible):
        while self.pas < pas_cible:
            dp = self.pas_exact()
            if dp == -1 and self.accelerer(pas_cible):
                continue
            ancien = self.noter()
            if ancien is not None:
                self.essayer_cycle(ancien, pas_cible)

    def ecrire(self, chemin):
        """Format de bb6/c/ruban2 : 0 de tête et de queue retirés (sauf la case de la tête)."""
        cases = (
            [(s, n) for s, n in self.gauche]
            + [(self.cur, 1)]
            + [(s, n) for s, n in reversed(self.droite)]
        )
        debut = self.t - sum(n for _, n in self.gauche)
        fusion = []
        for s, n in cases:
            if n <= 0:
                continue
            if fusion and fusion[-1][0] == s:
                fusion[-1][1] += n
            else:
                fusion.append([s, n])
        # retirer les 0 aux extrémités sans dépasser la tête
        tete_idx = self.t - debut
        while fusion and fusion[0][0] == 0:
            k = min(fusion[0][1], tete_idx)
            if k == 0:
                break
            fusion[0][1] -= k
            debut += k
            tete_idx -= k
            if fusion[0][1] == 0:
                fusion.pop(0)
            else:
                break
        fin_idx = sum(n for _, n in fusion) - 1
        while fusion and fusion[-1][0] == 0 and fin_idx > tete_idx:
            k = min(fusion[-1][1], fin_idx - tete_idx)
            fusion[-1][1] -= k
            fin_idx -= k
            if fusion[-1][1] == 0:
                fusion.pop()
            else:
                break
        with open(chemin, "w") as f:
            f.write(
                f"pas {self.pas} état {'ABCDEF'[self.etat]} tête {self.t} début {debut}\n"
            )
            f.write(" ".join(f"{s}:{n}" for s, n in fusion if n) + " \n")


def obstacle_vrai(fin_queue, trou):
    return fin_queue + 1 + trou


if __name__ == "__main__":
    m = Machine()
    cibles = list(zip(sys.argv[1::2], sys.argv[2::2]))
    for p, sortie in cibles:
        m.aller(int(p))
        m.ecrire(sortie)
        print(f"pas {m.pas} : ruban écrit dans {sortie}", flush=True)
    for e in m.evenements:
        print(*e)
    print(m.stats)
