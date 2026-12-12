"""Fichiers d'entrée de arrets.c (12 décembre, Opus) : compteurs courts de la grammaire et contextes courts.
Compteur (retour_k, tête sur le 0) : 1^(3k+1), blocs de L (0 1^(3x)), 0 1^(c+3j) ; listes PS0 d'au plus 2 chiffres de 0 à
3 ou de 3 chiffres de 0 à 2 ; k = 1, 2 ; c = 6, 7, 2 ; j = 0, 1, 2. Contextes : 0^n w, n = 4 à 7, w mot complet de
CONTEXTE3B finissant par 1, au plus LMAX cases, sans le motif interdit (si RESSERRE).
Usage : python3 generer.py LMAX RESSERRE(0|1) [tous|deux] [etroite]"""
import itertools
import sys
from pathlib import Path

ICI = Path(__file__).resolve().parent
sys.path.insert(0, str(ICI.parent))
from inv import PS0  # noqa: E402
from inv3 import CONTEXTE3B, MOTIF  # noqa: E402
from nfa import etats_apres  # noqa: E402


def blocs(L):
    return "".join("0" + "1" * (3 * x) for x in L)


def compteurs(mode):
    if mode == "deux":
        return [("[3;0] c=6 k=1 j=0", "1111" + blocs([3, 0]) + "0" + "1" * 6), ("[2;0] c=2 k=1 j=0", "1111" + blocs([2, 0]) + "0" + "11")]
    listes = [[]] + [list(t) for r in (1, 2) for t in itertools.product(range(4), repeat=r)] + \
             [list(t) for t in itertools.product(range(3), repeat=3)]
    out = []
    for L in listes:
        if not PS0(L):
            continue
        for k in (1, 2):
            for c in (6, 7, 2):
                for j in (0, 1, 2):
                    out.append((f"{L} c={c} k={k} j={j}", "1" * (3 * k + 1) + blocs(L) + "0" + "1" * (c + 3 * j)))
    return out


def contextes(lmax, resserre, G=CONTEXTE3B):
    out = []
    for n in range(4, 8):
        pile = [("", etats_apres(G, "0" * n))]
        while pile:
            w, S = pile.pop()
            if w and w[-1] == "1" and G.fin in S and not (resserre and MOTIF.search("0" * n + w)):
                out.append("0" * n + w)
            if len(w) < lmax:
                for ch in "01":
                    if not w and ch == "0":
                        continue
                    S2 = G.avancer(S, ch)
                    if S2:
                        pile.append((w + ch, S2))
    return out


if __name__ == "__main__":
    lmax, resserre = int(sys.argv[1]), sys.argv[2] == "1"
    mode = sys.argv[3] if len(sys.argv) > 3 else "tous"
    C = compteurs(mode)
    if len(sys.argv) > 4 and sys.argv[4] == "etroite":
        sys.path.insert(0, str(ICI))
        from etroite import ETROITE
        X = contextes(lmax, False, ETROITE)
    else:
        X = contextes(lmax, resserre)
    (ICI / "compteurs.txt").write_text("".join(s + "\n" for _, s in C))
    (ICI / "compteurs-noms.txt").write_text("".join(nm + "\n" for nm, _ in C))
    (ICI / "contextes.txt").write_text("".join(x + "\n" for x in X))
    print(len(C), "compteurs", len(X), "contextes")
