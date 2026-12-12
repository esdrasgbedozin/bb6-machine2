"""Machine 2 : calcul accéléré et exact d'un niveau entier (règles A, B, C, E1, E2 de bb6/regles2.py
et bb6/niveau2.py), sans itérer les passages un par un.

Idée. Un passage ne lit et ne modifie que la zone qui commence deux cases avant le premier bloc vide
(indices e-2, e-1, e, puis le suffixe). Le préfixe L[:e-2] est inerte : il n'intervient que dans le
coût de balayage, à raison de 6 x (longueur) + 18 x (somme) par passage. On définit donc la macro
G(Z, j, r) = « faire tourner le suffixe Z comme s'il était seul, jusqu'à ce qu'une retenue sorte
par la gauche » (premier bloc vide en tête de Z, ou en position 1 derrière un bloc de valeur 1, cas
où la règle a besoin de l'élément à gauche de Z). G renvoie (Z', j', nombre de passages, coût propre).
G est elle-même calculée par récurrence : tant que le premier bloc vide est à l'indice e >= 3, on
appelle G sur Z[e-2:] (mémoïsée), et on ajoute nombre x (6 (e-2) + 18 somme(Z[:e-2])) au coût.
Les passages où e <= 2 sont faits directement (un à un).

Les événements E1 et E2 ne concernent que le haut de la liste (retenue dans la marque) : ils sont
traités au niveau le plus haut, et les 34 passages d'un E2 sont faits un à un.

Usage : .venv/bin/python bb6/niveaux/accelere.py PAS TETE K0 J R BLOCS [--repere N] [--max PAS_MAX]
(mêmes conventions que bb6/c/regles2 ; BLOCS séparés par des virgules, vide autorisé)."""

from __future__ import annotations

import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regles2 import cout_decale, predire  # noqa: E402

sys.setrecursionlimit(100000)


class SansRegle(Exception):
    """Aucune règle ne s'applique (hors retenue vers la gauche)."""


def retenue_sort(Z):
    """Vrai si le prochain passage a besoin de l'élément situé à gauche de Z (retenue sortante)."""
    if not Z or 0 not in Z:
        return False
    e = Z.index(0)
    return e == 0 or (e == 1 and Z[0] == 1)


def passage_direct(Z, j, r):
    """Un passage sur Z seul ; renvoie (Z', j', coût) ou lève SansRegle."""
    c = cout_decale(list(Z), j, r)
    nom, L2, j2 = predire(list(Z), j)
    if L2 is None or c is None:
        raise SansRegle(nom)
    return tuple(L2), j2, c


@lru_cache(maxsize=None)
def G(Z, j, r):
    """Fait tourner le suffixe Z (tuple) jusqu'à la retenue sortante.
    Renvoie (Z', j', nombre de passages, coût propre)."""
    Z = tuple(Z)
    n = 0
    cout = 0
    while True:
        if retenue_sort(Z):
            return Z, j, n, cout
        if 0 not in Z:
            e = len(Z)
        else:
            e = Z.index(0)
        if 0 in Z and e >= 3:
            prefixe = Z[: e - 2]
            Z2, j, n2, c2 = G(Z[e - 2 :], j, r)
            n += n2
            cout += c2 + n2 * (6 * len(prefixe) + 18 * sum(prefixe))
            Z = prefixe + Z2
        else:
            Z, j, c = passage_direct(Z, j, r)
            n += 1
            cout += c


def niveau(pas, tete, k0, j, r, L, repere=None, pas_max=None):
    """Déroule un niveau entier. Renvoie un dictionnaire : état final (au moment de l'E1 qui précède
    l'E2 bloqué, comme regles2.c), liste des E2 (numéro, pas, tête, longueur), nombre de relevés,
    raison de l'arrêt, et les repères (premier retour au mur de pas >= k x repere) si demandé."""
    L = tuple(L)
    e2 = []
    reperes = []
    releves = 0
    prochain = (pas // repere + 1) * repere if repere else None
    while True:
        if pas_max is not None and pas >= pas_max:
            return dict(fin=(pas, tete, k0, j, r, L), e2=e2, releves=releves,
                        raison="pas maximal atteint", reperes=reperes)
        if repere and pas >= prochain:
            reperes.append((pas, tete, k0, j, L))
            while prochain <= pas:
                prochain += repere
        if k0 == 1 and len(L) >= 3 and L[0] == 1 and L[1] == 0 and L[2] == 1:
            pas, tete, k0, L = pas + 33, tete + 3, 3, L[3:]
            releves += 1
        elif k0 == 3:
            Z, jj, total = L, j, 0
            try:
                for _ in range(34):
                    Z, jj, c = passage_direct(Z, jj, r)
                    total += c
            except SansRegle:
                return dict(
                    fin=(pas, tete, k0, j, r, L),
                    e2=e2,
                    releves=releves,
                    raison="fin de niveau (E2 bloqué)",
                    reperes=reperes,
                )
            L, j = Z, jj
            pas, tete, k0 = pas + 6 + total, tete + 108, 1
            releves += 1
            e2.append((len(e2) + 1, pas, tete, len(L)))
        else:
            budget = (prochain - pas) if repere else None
            if pas_max is not None:
                budget = min(budget, pas_max - pas) if budget is not None else pas_max - pas
            try:
                Z, jj, n, c, fini = avancer(L, j, r, 0, budget)
            except SansRegle as ex:
                return dict(fin=(pas, tete, k0, j, r, L), e2=e2, releves=releves,
                            raison=f"aucune règle : {ex}", reperes=reperes)
            L, j, pas, tete, releves = Z, jj, pas + c, tete + 3 * n, releves + n
            if not fini:
                continue  # repère atteint : on repasse par le haut de la boucle
            if not (k0 == 1 and len(L) >= 3 and L[0] == 1 and L[1] == 0 and L[2] == 1):
                return dict(fin=(pas, tete, k0, j, r, L), e2=e2, releves=releves,
                            raison="aucune règle : retenue sortante hors E1", reperes=reperes)


def avancer(Z, j, r, extra, budget):
    """Comme G, avec un surcoût `extra` par passage (préfixe inerte) et un budget de pas :
    s'arrête au premier état dont le coût cumulé atteint le budget (fini = False), ou à la retenue
    sortante (fini = True). budget = None : pas de limite. Renvoie (Z', j', n, coût total, fini)."""
    Z = tuple(Z)
    n = 0
    cout = 0
    while True:
        if budget is not None and cout >= budget:
            return Z, j, n, cout, False
        if retenue_sort(Z):
            return Z, j, n, cout, True
        e = Z.index(0) if 0 in Z else len(Z)
        if 0 in Z and e >= 3:
            prefixe = Z[: e - 2]
            extra2 = extra + 6 * len(prefixe) + 18 * sum(prefixe)
            Z2, j2, n2, c2 = G(Z[e - 2 :], j, r)
            total = c2 + n2 * extra2
            if budget is None or cout + total < budget:
                Z, j, n, cout = prefixe + Z2, j2, n + n2, cout + total
            else:
                Z2, j2, n2, c2, fini = avancer(Z[e - 2 :], j, r, extra2, budget - cout)
                Z, j, n, cout = prefixe + Z2, j2, n + n2, cout + c2
                if not fini:
                    return Z, j, n, cout, False
        else:
            Z, j, c = passage_direct(Z, j, r)
            n += 1
            cout += c + extra


def main(argv):
    pas, tete, k0, j, r = (int(x) for x in argv[1:6])
    L = [int(x) for x in argv[6].split(",")] if len(argv) > 6 and argv[6] else []
    repere = int(argv[argv.index("--repere") + 1]) if "--repere" in argv else None
    pas_max = int(argv[argv.index("--max") + 1]) if "--max" in argv else None
    res = niveau(pas, tete, k0, j, r, L, repere, pas_max)
    for p, t, kk, jj, LL in res["reperes"]:
        print(
            f"repère pas {p} tête {t} marque {kk} queue T{jj} décalage {r} liste {','.join(map(str, LL))}"
        )
    for num, p, t, lg in res["e2"]:
        print(f"E2 n° {num} : pas {p} tête {t} longueur {lg}")
    p, t, kk, jj, rr, LL = res["fin"]
    print(
        f"{res['raison']} pas {p} tête {t} marque {kk} queue T{jj} décalage {rr} liste {','.join(map(str, LL))}"
    )
    print(f"relevés {res['releves']}, événements E2 {len(res['e2'])}")
    print(f"(mémo G : {G.cache_info().currsize} entrées)")


if __name__ == "__main__":
    main(sys.argv)
