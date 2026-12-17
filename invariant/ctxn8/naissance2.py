"""Second depliage du predicat CtxNaissance (seance Fable 13, 16 decembre 2026), PAR NIVEAUX.

Le premier depliage (naissance.py, point fixe sur les etats) n'atteint presque aucune mort : les regles de niveau
sont deterministes et une liste meurt apres des dizaines de passages, tandis que les collisions font exploser le
nombre d'etats. Ici la profondeur compte les EVENEMENTS autres qu'un passage (collision, reveil, fond, jonction) :
chaque depart de niveau est deroule par les regles de niveau (pas, E1 / fusion, pont) jusqu'a sa mort (liste figee,
vestige) ou son blocage, en au plus MAXPAS passages ; les etats traverses engendrent les departs de profondeur
suivante par les constructeurs de collision, de reveil et de jonction. Les restes nes portent les zeros que la mort
laisse surement (4 apres une liste figee, 2 apres un compteur de remontee mort, 0 apres un vestige), comme ResteN.

  python3 naissance2.py reel D [BUDGET]            : 44 981 vrais contextes, lectures EXACTE et FORME
  python3 naissance2.py gen LMAX SORTIE D [BUDGET] : contextes courts pour histoire/arrets.c
Sans tiret cadratin."""

import gzip
import json
import sys
from collections import Counter, deque
from pathlib import Path

ICI = Path(__file__).resolve().parent
sys.path.insert(0, str(ICI))
from naissance import (
    DEPARTS,
    HIST,
    OFFSETS,
    REGULIER,
    RM_DEPARTS,
    VESTIGES,
    blocks,
    coll,
    decoder,  # noqa: E402
    headok,
    liste_reveil_m,
    nz,
    pas,
    relecture,
    vide,
)


def niveau(k, c, L, j, maxpas):
    """Deroule un niveau : etats (k, c, L, j) traverses, et sa fin."""
    etats = []
    L = list(L)
    for _ in range(maxpas):
        etats.append((k, c, tuple(L), j))
        if k == 1 and L and L[0] == 0:
            if len(L) >= 2 and L[1] >= 1:
                return etats, ("figee", c, tuple(L), j)
            if L == [0]:
                return etats, ("figee0", c, tuple(L), j)
            return etats, ("bloque", "0 0 en tete a marque 1")
        if k == 1 and L == [1, 0]:
            return etats, ("vestige", c, j)
        if L[:2] == [1, 0] and len(L) >= 3:  # At_fusion10, toute marque (Atteint (S k)) ; E1 = cas x = 1
            k, L = L[2] + 2, L[3:]
            continue
        if k >= 2 and L and L[0] == 0:  # At_pont_bloc / At_pont_00
            if len(L) >= 2 and L[1] >= 1:
                k, L = L[1] + 1, L[2:]
            elif len(L) >= 2:
                k, L = 1, L[2:]
            else:
                return etats, ("bloque", "[0] a marque k >= 2")
            continue
        r = pas(L, j)
        if r is None:
            return etats, ("bloque", "sans regle")
        k, (L, j) = 1, r
    return etats, ("plafond",)


def deplier_niveaux(D=3, BUDGET=20000, MAXPAS=400, LMAX=12, XMAX=9, JMAX=9, MMAX=3):
    """Departs de niveau par profondeur d'evenements. Renvoie (restes : mot -> (origine, profondeur), stats)."""
    vus = set()
    file = deque()
    restes = {}
    figees = {}  # (c, L, j) -> profondeur  (listes figees nees, pour le reveil et les couches)
    vestiges = {}  # cF -> profondeur
    remontees = {}  # Ls -> profondeur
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
        if len(Ls) >= 2 and Ls[0] == 0 and Ls[1] >= 1:  # RN_remontee (mort au fond)
            s = "1" * (3 * Ls[1] + 4) + blocks(Ls[2:]) + "00"
            restes.setdefault(s, ("remontee", d, Ls))
            return
        if Ls == (1,):
            restes.setdefault("1" * 7, ("j7", d, Ls))  # RN_j7
            return
        r = vide(list(Ls))  # At_jonction
        if r:
            depart(1, 6, r[0], r[1], d)

    for s in DEPARTS:
        depart(*s, 0)
    for Ls in RM_DEPARTS:
        remontee(Ls, 0)
    traites = 0
    while file and traites < BUDGET:
        k, c, L, j, d = file.popleft()
        traites += 1
        etats, fin = niveau(k, c, L, j, MAXPAS)
        stats[fin[0]] += 1
        if d > D:
            continue
        if fin[0] == "figee":
            _, cF, LF, jF = fin
            s = (
                "1" * (3 * LF[1] + 4)
                + blocks(LF[2:])
                + "0"
                + "1" * (cF + 3 * jF)
                + "0000"
            )
            restes.setdefault(s, ("figee", d, cF, LF, jF))
            if (cF, LF, jF) not in figees:
                figees[(cF, LF, jF)] = d
                r = pas(list(LF[2:]), jF)  # At_reveil : la figee repart
                if r:
                    depart(1, cF, r[0], r[1], d + 1)
        elif fin[0] == "figee0":
            _, cF, LF, jF = fin
            restes.setdefault(
                "1" * (4 + cF + 3 * jF) + "0000", ("figee0", d, cF, LF, jF)
            )
        elif fin[0] == "vestige":
            _, cF, jF = fin
            if jF == 0 and cF in VESTIGES:
                a, cp = VESTIGES[cF]
                restes.setdefault(
                    "0" + "1" * (3 * a) + "0" + "1" * cp, ("vestige", d, cF)
                )
                vestiges.setdefault(cF, d)
        y1s = sorted({LF[1] - 1 for (_, LF, _) in figees})
        for k1, c1, L1, j1 in etats:
            L1 = list(L1)
            if k1 == 1 and c1 == 6:
                for m in range(MMAX + 1):  # At_rel_g0..g3 (reliquat 1^(3(m+2)))
                    depart(1, 6, L1, j1 + m, d + 1)
                    depart(1, 6, L1 + [j1 + 2], m, d + 1)
                    depart(1, 6, L1 + [j1 + 2, 0], m, d + 1)
                    depart(1, 6, L1 + [j1 + 2, 0, 0], m, d + 1)
                remontee(L1 + [j1 + 2, 1], d + 1)  # Rm_rel1 (reliquat 1^3)
                remontee(L1 + [j1 + 2, 0, 1], d + 1)
                remontee(L1 + [j1 + 2, 0, 0, 1], d + 1)
                for cF in vestiges:  # At_vest_*
                    a, cp = VESTIGES[cF]
                    for g in range(4):
                        depart(1, cp, L1 + relecture(g, j1, a), 0, d + 1)
                    if nz(L1):
                        depart(1, cp, L1 + [j1, a + 2], 0, d + 1)
                        depart(1, cp, L1 + [j1, 2, a], 0, d + 1)
                        depart(1, cp, L1 + [j1, 2, 0, a], 0, d + 1)
                        depart(1, cp, L1 + [j1, 2, 0, 0, a], 0, d + 1)
            if k1 == 1 and c1 == 7 and j1 >= 2 and 6 in vestiges:  # At_F10_7 (banc)
                depart(1, 2, L1 + [j1, 1, 1, 0, 1, 2, 0], 3, d + 1)
            cl = coll(L1, j1)
            if cl and c1 in REGULIER and y1s:  # Rm_couche
                Lp, jp = cl
                for g in REGULIER[c1]:
                    for y1 in y1s:
                        remontee(liste_reveil_m(y1, Lp, jp, c1, g), d + 1)
                if c1 == 7:
                    remontee(Lp + [jp + 1], d + 1)
                    remontee(Lp + [jp, 1, 0], d + 1)
    stats["departs traites"] = traites
    deplier_niveaux.vus = vus
    stats["departs en attente"] = len(file)
    stats["figees distinctes"] = len(figees)
    stats["remontees"] = len(remontees)
    return restes, stats


# ---------- lecture d'un contexte ----------
PIECES_SUITE = ("00", "111")


def accepte(w, RESTES, forme=False):
    """w = 0^n mot (zeros de fin implicites). Pile de strates  0^a debris reste. RESTES : mot -> origine."""
    w = w + "0000"
    n = len(w)
    last1 = w.rfind("1")
    par_run = {}
    for s in RESTES:
        m = len(s) - len(s.lstrip("1")) if s[0] == "1" else 0
        par_run.setdefault(m, []).append(s)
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
                pile.append(
                    x + 1
                )  # zero libre (piece 111 ou ecart) : un reste peut commencer juste apres
                if run > 0 and run % 3 == 0:
                    for suite in PIECES_SUITE:  # debris d'une piece mur_k / mur_pont
                        if w.startswith(suite, y):
                            pile.append(y + len(suite))
        for r in pos:
            if forme:
                for f in fins_reste_forme(w, r):
                    debuts.append(f)
            else:
                m = 0
                while r + m < n and w[r + m] == "1":
                    m += 1
                for s in par_run.get(m, []):
                    if w.startswith(s, r):
                        debuts.append(r + len(s))
    return False


def fins_reste_forme(w, r):
    """Fins possibles d'un reste de la FORME de ResteN commencant en r (sans verifier Atteint)."""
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
        fins.add(i)  # 1^7 (jonction de [1])
    if M == 6 and w.startswith("1" * 6 + "00" + "1" * 6 + "0" + "1" * 7, r):
        fins.add(r + 22)  # motif fixe d'absorption de Phi (RN_phi_motif, banc seulement ; ajout Opus 16 décembre)
    if M >= 6 and (M - 4 == 2 or M - 4 >= 5) and w.startswith("0000", i):
        fins.add(i + 4)  # 1^(4 + c + 3j) 0^4 (liste [0])
    if M >= 7 and (M - 4) % 3 == 0:
        p = i
        if w.startswith("00", p):
            fins.add(p + 2)  # remontee sans bloc
        while p < n and w[p] == "0":
            q = p + 1
            while q < n and w[q] == "1":
                q += 1
            run = q - p - 1
            if run == 0:
                p = q  # bloc vide
                if w.startswith("00", p):
                    fins.add(p + 2)
                continue
            if run % 3 == 0:
                if w.startswith("00", q):
                    fins.add(q + 2)  # remontee finissant par ce bloc
                if run >= 6 and w.startswith("0000", q):
                    fins.add(q + 4)  # queue c = 6 puis 4 zeros
                p = q
                continue
            if w.startswith("0000", q):
                fins.add(q + 4)  # queue c = 7 ou c = 2 puis 4 zeros
            break
    return fins


def controle_reel(D, BUDGET):
    RESTES, stats = deplier_niveaux(D=D, BUDGET=BUDGET)
    print(f"depliage par niveaux D={D} budget={BUDGET} :", dict(stats))
    print(f"{len(RESTES)} restes nes :", Counter(o[0] for o in RESTES.values()))
    for s, o in sorted(RESTES.items(), key=lambda t: (t[1][1], len(t[0])))[:25]:
        print("   ", s if len(s) < 70 else s[:70] + "...", o[:2], o[2:])
    d = json.load(gzip.open(HIST / "reel-contextes-bruts.json.gz"))
    tot = ok_exact = ok_forme = 0
    refus = []
    for cle, poids in d["contextes"].items():
        w = decoder(cle)
        tot += poids
        if accepte(w, RESTES, forme=False):
            ok_exact += poids
            ok_forme += poids
        elif accepte(w, RESTES, forme=True):
            ok_forme += poids
        elif len(refus) < 10:
            refus.append((poids, cle[:150]))
    print(
        f"vrais contextes : {tot} ; acceptes en lecture EXACTE : {ok_exact} ; en lecture FORME : {ok_forme}"
    )
    for x in refus:
        print("  refus FORME :", x)


def generer(LMAX, D, BUDGET):
    RESTES, stats = deplier_niveaux(D=D, BUDGET=BUDGET)
    print("restes :", len(RESTES), dict(stats), flush=True)
    RS = sorted(RESTES)
    pieces = ["0" + "1" * (3 * m) + s for m in range(1, 5) for s in PIECES_SUITE]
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
        controle_reel(
            int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 20000
        )
    elif sys.argv[1] == "gen":
        LMAX, sortie, D = int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
        BUDGET = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
        X = generer(LMAX, D, BUDGET)
        Path(sortie).write_text("".join(x + "\n" for x in X))
        print(len(X), "contextes ->", sortie)
