"""Miroir Python de LoiZeros.v (seance Fable 14, 17 decembre 2026) : Atteint8 / ResteC / CtxNW8.

Par rapport a seance21/naissance2.py :
  - depliage par niveaux IDENTIQUE, sauf que les constructeurs de collision (At_rel_g0 a g3, Rm_rel1, At_vest_*,
    At_F10_7) ne s'appliquent plus a un compteur MORT a marque 1 (liste [1; 0] ou bloc vide en tete : mort1) ;
  - les restes nes sont gardes comme COEURS (sans leurs zeros de fin) ;
  - la pile des strates exige HUIT zeros apres chaque coeur (CtxNW8), aussi bien pour la lecture des vrais contextes
    (accepte8, lecture par la forme) que pour la generation des contextes du banc d'arret (generer8).

  python3 naissance8.py reel                      : 44 981 vrais contextes, lecture FORME a huit zeros
  python3 naissance8.py gen LMAX SORTIE [sansfigee0] [D] [BUDGET] : contextes courts pour histoire/arrets.c
Sans tiret cadratin."""

import gzip
import json
import os
import sys
from collections import Counter, deque
from pathlib import Path

ICI = Path(__file__).resolve().parent
sys.path.insert(0, str(ICI))
import naissance2 as N  # noqa: E402
from naissance import (  # noqa: E402
    DEPARTS,
    HIST,
    REGULIER,
    RM_DEPARTS,
    VESTIGES,
    blocks,
    coll,
    decoder,
    liste_reveil_m,
    nz,
    pas,
    relecture,
    vide,
)

Z8 = int(os.environ.get("NZ", "8"))  # zeros exiges apres un coeur (8 ; NZ=4 pour l'ablation)


def mort1(L):
    L = list(L)
    return L == [1, 0] or (len(L) >= 1 and L[0] == 0)


def deplier8(D=1, BUDGET=5000, MAXPAS=400, LMAX=12, XMAX=9, JMAX=9, MMAX=3):
    """Comme naissance2.deplier_niveaux ; renvoie (coeurs : mot -> origine, stats). Collisions interdites aux morts."""
    vus = set()
    file = deque()
    coeurs = {}
    figees = {}
    vestiges = {}
    remontees = {}
    stats = Counter()

    def ok(k, c, L, j):
        return len(L) <= LMAX and all(x <= XMAX for x in L) and j <= JMAX and k <= 12

    def depart(k, c, L, j, d):
        L = tuple(L)
        if ok(k, c, L, j) and (k, c, L, j) not in vus:
            vus.add((k, c, L, j))
            file.append((k, c, L, j, d))

    def remontee(Ls, d):
        Ls = tuple(Ls)
        if len(Ls) > LMAX or any(x > XMAX for x in Ls) or Ls in remontees:
            return
        remontees[Ls] = d
        if len(Ls) >= 2 and Ls[0] == 0 and Ls[1] >= 1:  # RC_remontee
            coeurs.setdefault(
                "1" * (3 * Ls[1] + 4) + blocks(Ls[2:]), ("remontee", d, Ls)
            )
            return
        if Ls == (1,):
            coeurs.setdefault("1" * 7, ("j7", d, Ls))  # RC_j7
            return
        r = vide(list(Ls))  # A8_jonction
        if r:
            depart(1, 6, r[0], r[1], d)

    for s in DEPARTS:
        depart(*s, 0)
    for Ls in RM_DEPARTS:
        remontee(Ls, 0)
    coeurs.setdefault(
        "1" * 6 + "00" + "1" * 6 + "0" + "1" * 7, ("motif", 0, None)
    )  # RC_motif
    traites = 0
    while file and traites < BUDGET:
        k, c, L, j, d = file.popleft()
        traites += 1
        etats, fin = N.niveau(k, c, L, j, MAXPAS)
        stats[fin[0]] += 1
        if d > D:
            continue
        if fin[0] == "figee":
            _, cF, LF, jF = fin
            coeurs.setdefault(
                "1" * (3 * LF[1] + 4) + blocks(LF[2:]) + "0" + "1" * (cF + 3 * jF),
                ("figee", d, cF, LF, jF),
            )
            if (cF, LF, jF) not in figees:
                figees[(cF, LF, jF)] = d
                r = pas(list(LF[2:]), jF)  # A8_reveil
                if r:
                    depart(1, cF, r[0], r[1], d + 1)
        elif fin[0] == "figee0":
            _, cF, LF, jF = fin
            coeurs.setdefault("1" * (4 + cF + 3 * jF), ("figee0", d, cF, LF, jF))
        elif fin[0] == "vestige":
            _, cF, jF = fin
            if jF == 0 and cF in VESTIGES:
                a, cp = VESTIGES[cF]
                coeurs.setdefault(
                    "0" + "1" * (3 * a) + "0" + "1" * cp, ("vestige", d, cF)
                )
                vestiges.setdefault(cF, d)
        y1s = sorted({LF[1] - 1 for (_, LF, _) in figees})
        for k1, c1, L1, j1 in etats:
            L1 = list(L1)
            mort = k1 == 1 and mort1(
                L1
            )  # LoiZeros : pas de collision pour un compteur mort
            if k1 == 1 and c1 == 6 and not mort:
                for m in range(MMAX + 1):
                    depart(1, 6, L1, j1 + m, d + 1)
                    depart(1, 6, L1 + [j1 + 2], m, d + 1)
                    depart(1, 6, L1 + [j1 + 2, 0], m, d + 1)
                    depart(1, 6, L1 + [j1 + 2, 0, 0], m, d + 1)
                remontee(L1 + [j1 + 2, 1], d + 1)
                remontee(L1 + [j1 + 2, 0, 1], d + 1)
                remontee(L1 + [j1 + 2, 0, 0, 1], d + 1)
                for cF in vestiges:
                    a, cp = VESTIGES[cF]
                    for g in range(4):
                        depart(1, cp, L1 + relecture(g, j1, a), 0, d + 1)
                    if nz(L1):
                        depart(1, cp, L1 + [j1, a + 2], 0, d + 1)
                        depart(1, cp, L1 + [j1, 2, a], 0, d + 1)
                        depart(1, cp, L1 + [j1, 2, 0, a], 0, d + 1)
                        depart(1, cp, L1 + [j1, 2, 0, 0, a], 0, d + 1)
            if (
                k1 == 1 and c1 == 7 and j1 >= 2 and 6 in vestiges and not mort
            ):  # A8_F10_7 (banc)
                depart(1, 2, L1 + [j1, 1, 1, 0, 1, 2, 0], 3, d + 1)
            cl = coll(L1, j1)  # coll exclut deja mort1 (coll_pas_mort1)
            if cl and c1 in REGULIER and y1s:
                Lp, jp = cl
                for g in REGULIER[c1]:
                    for y1 in y1s:
                        remontee(liste_reveil_m(y1, Lp, jp, c1, g), d + 1)
                if c1 == 7:
                    remontee(Lp + [jp + 1], d + 1)
                    remontee(Lp + [jp, 1, 0], d + 1)
    stats["departs traites"] = traites
    stats["departs en attente"] = len(file)
    stats["figees distinctes"] = len(figees)
    stats["remontees"] = len(remontees)
    return coeurs, stats


# ---------- lecture d'un vrai contexte : pile des strates a huit zeros, lecture par la forme ----------
def fins_coeur_forme(w, r):
    """Fins possibles d'un COEUR de la forme de ResteC commencant en r (les zeros garantis ne sont pas inclus)."""
    fins = set()
    n = len(w)
    if w[r] == "0":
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
        fins.add(i)  # 1^7
    if M == 6 and w.startswith("1" * 6 + "00" + "1" * 6 + "0" + "1" * 7, r):
        fins.add(r + 22)  # motif du depart
    if M >= 6 and (M - 4 == 2 or M - 4 >= 5):
        fins.add(i)  # 1^(4 + c + 3j) (liste [0])
    if M >= 7 and (M - 4) % 3 == 0:
        p = i
        fins.add(p)  # remontee sans bloc
        while p < n and w[p] == "0":
            q = p + 1
            while q < n and w[q] == "1":
                q += 1
            run = q - p - 1
            if run == 0:
                p = q  # bloc vide
                fins.add(p)  # remontee finissant par un bloc vide
                continue
            if run % 3 == 0:
                fins.add(q)  # remontee finissant par ce bloc, ou queue c = 6 (run >= 6)
                p = q
                continue
            fins.add(q)  # queue c = 7 ou c = 2
            break
    return fins


def accepte8(w):
    """w = 0^n mot. Pile  0^a debris coeur 0^8 ... ; zeros de fin implicites."""
    w = w + "0" * Z8
    n = len(w)
    last1 = w.rfind("1")
    debuts = [0]
    vus = set()
    while debuts:
        p = debuts.pop()
        if p in vus:
            continue
        vus.add(p)
        pos = set()
        pile = [p]
        while pile:
            x = pile.pop()
            if x in pos:
                continue
            pos.add(x)
            if x > last1:
                return True
            if w[x] == "0":
                y = x + 1
                while y < n and w[y] == "1":
                    y += 1
                run = y - x - 1
                pile.append(x + 1)
                if run > 0 and run % 3 == 0:
                    for suite in N.PIECES_SUITE:
                        if w.startswith(suite, y):
                            pile.append(y + len(suite))
        for r in pos:
            for ce in fins_coeur_forme(w, r):
                if w.startswith("0" * Z8, ce):
                    debuts.append(ce + Z8)
    return False


def controle_reel():
    d = json.load(gzip.open(HIST / "reel-contextes-bruts.json.gz"))
    tot = ok8 = 0
    refus = []
    for cle, poids in d["contextes"].items():
        w = decoder(cle)
        tot += poids
        if accepte8(w):
            ok8 += poids
        else:
            refus.append((poids, cle))
    print(
        f"vrais contextes : {tot} ; acceptes par la pile a huit zeros (lecture FORME) : {ok8} ; refus : {len(refus)} cles"
    )
    for x in sorted(refus, reverse=True)[:12]:
        print("  refus :", x[0], x[1][:160])
    return tot, ok8, refus


def generer8(LMAX, D, BUDGET, sans0=False):
    coeurs, stats = deplier8(D=D, BUDGET=BUDGET)
    print(
        "coeurs :",
        len(coeurs),
        dict(stats),
        Counter(o[0] for o in coeurs.values()),
        flush=True,
    )
    RS = sorted(
        s + "0" * Z8 for s, o in coeurs.items() if not (sans0 and o[0] == "figee0")
    )
    pieces = ["0" + "1" * (3 * m) + s for m in range(1, 5) for s in N.PIECES_SUITE]
    out = set()

    def strates(prefix):
        if prefix[-1] == "1":
            out.add(prefix)
        for a in range(0, 8):
            base = prefix + "0" * a
            if len(base) > LMAX:
                break
            for p in [""] + pieces:
                b2 = base + p
                if len(b2) > LMAX:
                    continue
                if p:
                    out.add(b2.rstrip("0"))
                for s in RS:
                    if len(b2) + len(s) <= LMAX:
                        strates(b2 + s)

    for n0 in range(4, 8):
        strates("0" * n0)
    return sorted(x for x in out if "1" in x)


if __name__ == "__main__":
    if sys.argv[1] == "reel":
        controle_reel()
    elif sys.argv[1] == "gen":
        LMAX, sortie = int(sys.argv[2]), sys.argv[3]
        sans0 = "sansfigee0" in sys.argv
        nums = [int(a) for a in sys.argv[4:] if a.isdigit()]
        D = nums[0] if nums else 1
        BUDGET = nums[1] if len(nums) > 1 else 5000
        X = generer8(LMAX, D, BUDGET, sans0)
        Path(sortie).write_text("".join(x + "\n" for x in X))
        print(len(X), "contextes ->", sortie)
    elif sys.argv[1] == "depliage":
        D = int(sys.argv[2]) if len(sys.argv) > 2 else 1
        BUDGET = int(sys.argv[3]) if len(sys.argv) > 3 else 5000
        coeurs, stats = deplier8(D=D, BUDGET=BUDGET)
        print(dict(stats))
        print(len(coeurs), "coeurs :", Counter(o[0] for o in coeurs.values()))
        for s, o in sorted(coeurs.items(), key=lambda t: (t[1][1], len(t[0])))[:30]:
            print("   ", s if len(s) < 70 else s[:70] + "...", o)
