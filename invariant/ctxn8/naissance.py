"""Miroir Python de bb6/preuves/machine2/CtxNaissance.v (seance Fable 13, 16 decembre 2026).

Le predicat Rocq est inductif et non regulier : on le DEPLIE par iteration de point fixe bornee (profondeur D,
longueur des listes <= LMAX, chiffres <= XMAX, queue j <= JMAX, marque k <= KMAX, m des reliquats <= MMAX). Chaque
constructeur de Atteint / Remontee est une regle de cloture ; les relations `pas` (Defs.v), `vide` (Jonction.v),
`coll` (ReveilGeneral.v) sont transcrites fonction par fonction.

Deux controles :
  python3 naissance.py reel [D]      : les 44 981 vrais contextes (histoire/reel-contextes-bruts.json.gz), en deux
                                       lectures : EXACTE (restes engendres par le depliage) et FORME (toute liste figee
                                       de la forme reste_vide, sans verifier que la liste a pu mourir) ;
  python3 naissance.py gen LMAX SORTIE [D] : contextes courts (<= LMAX cases) construits par la pile des strates avec
                                       les restes EXACTS, pour histoire/arrets.c.
Sans tiret cadratin."""

import gzip
import itertools
import json
import sys
from pathlib import Path

ICI = Path(__file__).resolve().parent
HIST = ICI.parent / "histoire"

OFFSETS = (6, 7, 2)
VESTIGES = {6: (2, 7), 7: (4, 2), 2: (1, 6)}  # cF -> (a, c')  (VestigeF8.vestige_de)
REGULIER = {6: (0, 1, 2, 3), 7: (1, 3), 2: (2, 3)}  # ReveilGeneral.regulier


def nz(L):
    return all(x >= 1 for x in L)


def headok(L):
    return not L or L[0] >= 1


def pas(L, j):
    """Defs.pas, comme fonction (les regles sont exclusives entre elles)."""
    L = list(L)
    if nz(L):
        return L + [j], 0  # pas_A
    e = L.index(0)
    if e == 0:
        return None
    n, P, X = L[e - 1], L[: e - 1], L[e + 1 :]
    if n >= 2:  # pas_B, m = n - 2
        Xb, jb = ([X[0] + 1] + X[1:], j) if X else ([], j + 1)
        r = pas(Xb, jb)
        if r is None:
            return None
        return P + [n - 2, 1] + r[0], r[1]
    if not P:  # "1 0" en tete : pas de regle
        return None
    a = P[-1]
    if not X:
        return P[:-1], a + 1 + j  # pas_C0
    if X[0] >= 1:
        return P[:-1] + [a + 1 + X[0]] + X[1:], j  # pas_C1
    return None


def coll(L, j):
    """ReveilGeneral.coll : la liste du compteur qui heurte, apres la regle B emboitee."""
    L = list(L)
    if nz(L):
        return L, j
    e = L.index(0)
    if e == 0 or L[e - 1] < 2:
        return None
    X = L[e + 1 :]
    Xb, jb = ([X[0] + 1] + X[1:], j) if X else ([], j + 1)
    r = coll(Xb, jb)
    if r is None:
        return None
    return L[: e - 1] + [L[e - 1] - 2, 1] + r[0], r[1]


def vide(Ls):
    """Jonction.vide : premier passage d'un compteur de remontee (queue vide), decalage 6."""
    Ls = list(Ls)
    if not Ls:
        return None
    v, P = Ls[-1], Ls[:-1]
    if v >= 2:  # vide_A
        return pas(P, v - 2)
    if v == 1:  # vide_C
        if len(P) >= 1 and nz(P):
            return P[:-1], P[-1] - 1
        return None
    # v = 0
    if len(P) >= 1 and P[-1] >= 2 and nz(P):  # vide_B0
        return P[:-1] + [P[-1] - 2], 0
    if 0 in Ls:  # vide_B
        e = Ls.index(0)
        if e == 0 or Ls[e - 1] < 2:
            return None
        Y = Ls[e + 1 :]
        if not Y or Y[0] < 1:
            return None
        r = vide(Y)
        if r is None:
            return None
        return Ls[: e - 1] + [Ls[e - 1] - 2, 1] + r[0], r[1]
    return None


def relecture(g, j, a):
    return {0: [j + 2 + a], 1: [j + 2, a], 2: [j + 2, 0, a]}.get(g, [j + 2, 0, 0, a])


def liste_reveil_m(mm, L, j, c, g):
    L = list(L)
    if (c, g) == (6, 0):
        return L + [j + 2 + mm]
    if (c, g) == (6, 1):
        return L + [j + 2, mm]
    if (c, g) == (6, 2):
        return L + [j, 1, mm + 1]
    if (c, g) == (6, 3):
        return L + [j, 1, 1, mm]
    if (c, g) in ((7, 1), (7, 3)):
        return [mm]
    if (c, g) == (2, 2):
        return L + [j, 0, 0, 0, 1]
    if (c, g) == (2, 3):
        return L + [j]
    return L


DEPARTS = [
    (1, 6, (3, 0), 0),
    (1, 2, (1, 4, 0), 0),
    (1, 7, (2, 2, 1, 1, 3, 4, 2, 1, 3, 2), 6),
    (1, 2, (2, 0), 0),
    (1, 2, (2, 3, 1, 0), 0),
]
RM_DEPARTS = [(2, 2, 2, 0, 0, 0, 1)]


def deplier(D=6, LMAX=8, XMAX=6, JMAX=6, KMAX=8, MMAX=4):
    """Point fixe borne : renvoie (Atteint : dict etat -> profondeur, Remontee : dict liste -> profondeur)."""

    def ok(k, c, L, j):
        return k <= KMAX and len(L) <= LMAX and all(x <= XMAX for x in L) and j <= JMAX

    def okr(L):
        return len(L) <= LMAX and all(x <= XMAX for x in L)

    A = {s: 0 for s in DEPARTS}
    R = {s: 0 for s in RM_DEPARTS}
    for d in range(1, D + 1):
        nouveaux_A, nouveaux_R = {}, {}

        def addA(k, c, L, j):
            L = tuple(L)
            if (
                ok(k, c, L, j)
                and (k, c, L, j) not in A
                and (k, c, L, j) not in nouveaux_A
            ):
                nouveaux_A[(k, c, L, j)] = d

        def addR(L):
            L = tuple(L)
            if okr(L) and L not in R and L not in nouveaux_R:
                nouveaux_R[L] = d

        vestiges = [(cF,) + VESTIGES[cF] for cF in OFFSETS if (1, cF, (1, 0), 0) in A]
        figees = [
            (c, L[1] - 1, L[2:], j)
            for (k, c, L, j) in A
            if k == 1 and len(L) >= 2 and L[0] == 0 and L[1] >= 1
        ]
        y1s = sorted({y1 for (_, y1, _, _) in figees})
        for k, c, L, j in A:
            L = list(L)
            r = pas(L, j)
            if r:
                addA(1, c, r[0], r[1])  # At_pas
            if k == 1 and L[:3] == [1, 0, 1] and headok(L[3:]):
                addA(3, c, L[3:], j)  # At_E1
            if len(L) >= 3 and L[0] == 1 and L[1] == 0:
                addA(L[2] + 2, c, L[3:], j)  # At_fusion10
            if k >= 2 and len(L) >= 2 and L[0] == 0:
                if L[1] >= 1:
                    addA(L[1] + 1, c, L[2:], j)  # At_pont_bloc (y + 2 = L[1] + 1)
                else:
                    addA(1, c, L[2:], j)  # At_pont_00
            if k == 1 and c == 6:
                for m in range(MMAX + 1):  # At_rel_g0..g3
                    addA(1, 6, L, j + m)
                    addA(1, 6, L + [j + 2], m)
                    addA(1, 6, L + [j + 2, 0], m)
                    addA(1, 6, L + [j + 2, 0, 0], m)
                addR(L + [j + 2, 1])  # Rm_rel1_g1..g3
                addR(L + [j + 2, 0, 1])
                addR(L + [j + 2, 0, 0, 1])
                for cF, a, cp in vestiges:  # At_vest_*
                    for g in range(4):
                        addA(1, cp, L + relecture(g, j, a), 0)
                    if nz(L):
                        addA(1, cp, L + [j, a + 2], 0)
                        addA(1, cp, L + [j, 2, a], 0)
                        addA(1, cp, L + [j, 2, 0, a], 0)
                        addA(1, cp, L + [j, 2, 0, 0, a], 0)
            if k == 1 and c == 7 and j >= 2 and (1, 6, (1, 0), 0) in A:
                addA(1, 2, L + [j, 1, 1, 0, 1, 2, 0], 3)  # At_F10_7 (banc)
            cl = coll(L, j)
            if (
                cl and c in REGULIER and figees
            ):  # Rm_couche (le compteur heurte une figee)
                Lp, jp = cl
                for g in REGULIER[c]:
                    for y1 in y1s:
                        addR(liste_reveil_m(y1, Lp, jp, c, g))
                if c == 7:
                    addR(Lp + [jp + 1])  # Rm_couche_7_1
                    addR(Lp + [jp, 1, 0])  # Rm_couche_7_3
        for cF, y1, Yp, jF in figees:  # At_reveil
            r = pas(list(Yp), jF)
            if r:
                addA(1, cF, r[0], r[1])
        for Ls in R:  # At_jonction
            r = vide(Ls)
            if r:
                addA(1, 6, r[0], r[1])
        if not nouveaux_A and not nouveaux_R:
            break
        A.update(nouveaux_A)
        R.update(nouveaux_R)
    return A, R


def blocks(Y):
    return "".join("0" + "1" * (3 * x) for x in Y)


def restes(A, R):
    """Les restes nes (ResteN), en mots sur {0, 1}, avec leur origine."""
    out = {}
    for k, c, L, j in A:
        if k != 1:
            continue
        if len(L) >= 2 and L[0] == 0 and L[1] >= 1:
            s = "1" * (3 * L[1] + 4) + blocks(L[2:]) + "0" + "1" * (c + 3 * j)
            out.setdefault(s, ("figee", c, L, j))
        if L == (0,):
            out.setdefault("1" * (4 + c + 3 * j), ("figee0", c, L, j))
        if L == (1, 0) and j == 0 and c in VESTIGES:
            a, cp = VESTIGES[c]
            out.setdefault("0" + "1" * (3 * a) + "0" + "1" * cp, ("vestige", c, L, j))
    for L in R:
        if len(L) >= 2 and L[0] == 0 and L[1] >= 1:
            out.setdefault(
                "1" * (3 * L[1] + 4) + blocks(L[2:]), ("remontee", None, L, None)
            )
        if L == (1,):
            out.setdefault("1" * 7, ("j7", None, L, None))
    return out


# ---------- lecture d'un contexte : la pile des strates ----------
def fins_reste_forme(w, r):
    """Positions de fin possibles d'un reste de la FORME reste_vide / vestige / 1^7 commencant en r."""
    fins = set()
    n = len(w)
    if w.startswith("0", r):  # vestige avec son zero de tete : 0 1^(3a) 0 1^c'
        for a, cp in VESTIGES.values():
            s = "0" + "1" * (3 * a) + "0" + "1" * cp
            if w.startswith(s, r):
                fins.add(r + len(s))
        return fins
    i = r
    while i < n and w[i] == "1":
        i += 1
    M = i - r
    if M == 7:
        fins.add(i)  # 1^7 (jonction de [1])
    if (
        M >= 6
        and M - 4 >= 2
        and ((M - 4) % 3 == 0 or (M - 4) % 3 == 1 or (M - 4) % 3 == 2 and (M - 4) >= 2)
    ):
        if (M - 4) in (2,) or (M - 4) >= 5:
            fins.add(i)  # 1^(4 + c + 3j), liste [0]
    if M >= 7 and (M - 4) % 3 == 0:
        # marque fondue 1^(3 y1 + 4), puis des blocs 0 1^(3x), puis une queue 0 1^(c + 3j) ou rien (remontee)
        p = i
        fins.add(p)  # remontee sans bloc
        while p < n and w[p] == "0":
            q = p + 1
            while q < n and w[q] == "1":
                q += 1
            run = q - p - 1
            if run == 0:
                # bloc vide : on continue (chiffre 0) ; aucune queue vide
                fins.add(q)
                p = q
                continue
            if run % 3 == 0:
                fins.add(
                    q
                )  # bloc x = run / 3 (remontee), ou queue c = 6, j = run/3 - 2
                p = q
                continue
            fins.add(q)  # queue c = 7 ou c = 2
            break
    return fins


def accepte(w, RESTES, forme=False):
    """w = 0^n mot ; les zeros de fin sont implicites. RESTES : dict mot -> origine (lecture exacte)."""
    w = w + "0000"
    n = len(w)
    par_run = {}
    for s in RESTES:
        if s[0] == "1":
            m = len(s) - len(s.lstrip("1"))
            par_run.setdefault(m, []).append(s)
        else:
            par_run.setdefault(0, []).append(s)
    debuts = {0}
    vus = set()
    while debuts:
        p = debuts.pop()
        if p in vus:
            continue
        vus.add(p)
        # 0^a, puis des debris de pieces (000 | 0 1^(3m) 0 0 | 0 1^(3m) 0 111), puis un reste
        pos = set()
        q = p
        pos.add(q)
        while q < n and w[q] == "0":
            q += 1
            pos.add(q)
        if q >= n or set(w[q:]) <= {"0"}:
            return True
        # pieces : depuis chaque position de pos commencant par 0 1^(3m) 0 0 ou 0 1^(3m) 0 111
        pile = list(pos)
        while pile:
            x = pile.pop()
            if x < n and w[x] == "0":
                y = x + 1
                while y < n and w[y] == "1":
                    y += 1
                run = y - x - 1
                if run > 0 and run % 3 == 0:
                    for suite in ("00", "111"):
                        if w.startswith(suite, y):
                            z = y + len(suite)
                            # apres une piece, des zeros libres (pieces 111) puis une autre piece
                            if z not in pos:
                                pos.add(z)
                                pile.append(z)
                            zz = z
                            while zz < n and w[zz] == "0":
                                zz += 1
                                if zz not in pos:
                                    pos.add(zz)
                                    pile.append(zz)
        for r in pos:
            if r >= n or set(w[r:]) <= {"0"}:
                return True
            if forme:
                for f in fins_reste_forme(w, r):
                    debuts.add(f)
            else:
                m = 0
                if w[r] == "1":
                    while r + m < n and w[r + m] == "1":
                        m += 1
                for s in par_run.get(m, []):
                    if w.startswith(s, r):
                        debuts.add(r + len(s))
    return False


def decoder(cle):
    n, mot = cle.split("|", 1)
    suites = [(int(t.split("^")[0]), int(t.split("^")[1])) for t in mot.split()]
    LONG = 300
    return "0" * min(int(n), 48) + "".join(
        str(s) * (x if x <= LONG else 270 + (x - 270) % 3) for s, x in suites
    )


def controle_reel(D):
    A, R = deplier(D=D)
    RESTES = restes(A, R)
    print(
        f"depliage D={D} : {len(A)} compteurs atteignables, {len(R)} listes de remontee, {len(RESTES)} restes nes"
    )
    for s, o in sorted(RESTES.items(), key=lambda t: len(t[0]))[:12]:
        print("   ", s if len(s) < 60 else s[:60] + "...", o)
    d = json.load(gzip.open(HIST / "reel-contextes-bruts.json.gz"))
    tot = ok_exact = ok_forme = 0
    refus_forme = []
    for cle, poids in d["contextes"].items():
        w = decoder(cle)
        tot += poids
        if accepte(w, RESTES, forme=False):
            ok_exact += poids
            ok_forme += poids
        elif accepte(w, RESTES, forme=True):
            ok_forme += poids
        elif len(refus_forme) < 8:
            refus_forme.append(cle[:160])
    print(
        f"vrais contextes : {tot} ; acceptes en lecture EXACTE : {ok_exact} ; en lecture FORME : {ok_forme}"
    )
    for x in refus_forme:
        print("  refus FORME :", x)
    return A, R, RESTES


def generer(LMAX, D):
    """Contextes 0^n w (n = 4..7, w finit par 1, <= LMAX cases) : strates 0^a debris reste, restes EXACTS."""
    A, R = deplier(D=D)
    RESTES = sorted(restes(A, R))
    pieces = ["0" + "1" * (3 * m) + s for m in range(1, 5) for s in ("00", "111")]
    out = set()

    def strates(prefix):
        if len(prefix) > LMAX:
            return
        if prefix and prefix[-1] == "1":
            out.add(prefix)
        for a in range(0, 8):
            base = prefix + "0" * a
            if len(base) > LMAX:
                break
            for p in [""] + pieces:
                b2 = base + p
                if len(b2) > LMAX:
                    continue
                if p and b2[-1] == "1":
                    out.add(b2)
                for s in RESTES:
                    if len(b2) + len(s) <= LMAX and (
                        a + len(p) > 0 or prefix.endswith("0") or not prefix
                    ):
                        strates(b2 + s)

    for n0 in range(4, 8):
        strates("0" * n0)
    return sorted(x for x in out if x.rstrip("0") and len(x) <= LMAX)


if __name__ == "__main__":
    assert pas([3, 0], 0) == ([1, 1, 1], 0) and pas([1, 4, 0], 0) == ([1, 2, 1, 1], 0)
    assert (
        pas([1, 0, 1], 0) is None
        and vide([2, 2, 0]) == ([2, 0], 0)
        and vide([1]) is None
    )
    assert vide([3, 1]) == ([], 2) and coll([2, 0, 1], 0) == ([0, 1, 2], 0)
    if sys.argv[1] == "reel":
        controle_reel(int(sys.argv[2]) if len(sys.argv) > 2 else 6)
    elif sys.argv[1] == "gen":
        LMAX, sortie = int(sys.argv[2]), sys.argv[3]
        D = int(sys.argv[4]) if len(sys.argv) > 4 else 6
        X = generer(LMAX, D)
        Path(sortie).write_text("".join(x + "\n" for x in X))
        print(len(X), "contextes ->", sortie)
