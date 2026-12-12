"""Règle de passage de la page de ZohuODoVsO (machine 2), écrite en réécritures, et confrontée à
la table calculée par la machine (bb6/resultats/machine2/table-passages.json)."""

import collections
import json
import sys


def predire(blocs, j):
    """Renvoie (nom de la règle, liste, queue) ou (nom, None, None) si la règle ne dit rien."""
    if 0 not in blocs:
        return ("A : Tj -> j T0", blocs + [j], 0) if j >= 1 else ("A : T0 -> 0 T0", blocs + [0], 0)
    e = blocs.index(0)
    if e == 0:
        return ("non couvert : bloc vide en tête", None, None)
    n, reste = blocs[e - 1], blocs[e + 1:]
    if n >= 2:
        if not reste and j == 0:
            return ("B : n 0 T0 -> (n-2) 1 1 T0", blocs[:e - 1] + [n - 2, 1, 1], 0)
        if reste and reste[0] == 1:
            nom, liste, q = predire(reste[1:], j)
            if liste is None:
                return ("B : n 0 1 Y, Y non prédit", None, None)
            return ("B : n 0 1 Y -> (n-2) 1 2 pas(Y)", blocs[:e - 1] + [n - 2, 1, 2] + liste, q)
        # forme générale (9 décembre 2026, banc : 1 116 cas sur 1 116) : f(b Y) = (b+1) pas(Y),
        # f(Tj) = (j+1) T0 ; les formes ci-dessus en sont les cas b = 1 et T0
        if not reste:
            return ("B : n 0 Tj -> (n-2) 1 (j+1) T0", blocs[:e - 1] + [n - 2, 1, j + 1], 0)
        nom, liste, q = predire(reste[1:], j)
        if liste is None:
            return ("B : n 0 b Y, Y non prédit", None, None)
        return ("B : n 0 b Y -> (n-2) 1 (b+1) pas(Y)", blocs[:e - 1] + [n - 2, 1, reste[0] + 1] + liste, q)
    a = blocs[e - 2] if e >= 2 else None
    if a is None:
        return ("non couvert : n = 1 sans a", None, None)
    if not reste and j == 0:
        return ("C : a 1 0 T0 -> T(a+1)", blocs[:e - 2], a + 1)
    if reste and reste[0] == 1:
        return ("C : a 1 0 1 Y -> (a+2) Y", blocs[:e - 2] + [a + 2] + reste[1:], j)
    return ("C : autre", None, None)


def finale(blocs, j):
    """Nom de la règle finalement appliquée (en descendant dans la forme récursive de B)."""
    nom, _, _ = predire(blocs, j)
    if nom.startswith("B : n 0 1 Y") or nom.startswith("B : n 0 b Y"):
        e = blocs.index(0)
        return finale(blocs[e + 2:], j)
    return nom


def cout_decale(blocs, j, r):
    """Coût avec une queue décalée de r cases (1^(6 + 3j + r)) : r = 1 : +8 pas si la règle finale
    est A ou B (la tête va jusqu'à la queue) ; r = -4 (queue 1^(2 + 3j), vue dans les remontées) :
    -36 pas dans ce cas ; règle finale C : coût inchangé. Autres r non étudiés (None)."""
    c = cout(blocs, j)
    if c is None or r == 0:
        return c
    if r not in (1, -4):
        return None
    return c + (0 if finale(blocs, j).startswith("C") else (8 if r == 1 else -36))


def cout(blocs, j):
    """Coût exact en pas d'un passage (d'un retour au mur au suivant) : 6 N + 18 S pour le
    balayage des N blocs (de somme S) avant le premier bloc vide, plus 75 + 18 j (règle A),
    93 + 18 j (règle B finale, j = 0 pour la forme T0), 9 (règle C), ou 24 + 18 b + coût de la
    règle appliquée à Y (B récursive, b = bloc qui suit le vide ; 42 pour b = 1)."""
    nom, liste, _ = predire(blocs, j)
    if liste is None:
        return None
    e = blocs.index(0) if 0 in blocs else len(blocs)
    balayage = 6 * e + 18 * sum(blocs[:e])
    if nom.startswith("A"):
        return 75 + 18 * j + balayage
    if nom.startswith("B : n 0 1 Y") or nom.startswith("B : n 0 b Y"):
        return 24 + 18 * blocs[e + 1] + balayage + cout(blocs[e + 2:], j)  # 42 pour b = 1
    if nom.startswith("B : n 0 Tj"):
        return 93 + 18 * j + balayage
    return (93 if nom.startswith("B") else 9) + balayage


if __name__ == "__main__":
    t = [x for x in json.load(open(sys.argv[1])) if x["k0"] == 1]
    bilan = collections.defaultdict(lambda: [0, 0, 0])  # juste, faux, non applicable
    for x in t:
        nom, liste, queue = predire(x["blocs"], x["j"])
        r = x["resultat"]
        if liste is None:
            bilan[nom][2] += 1
        elif (r is not None and r[0] == 1 and r[1] == liste and r[2] == queue and x["mur"] == 3
              and x["cout"] == cout(x["blocs"], x["j"])):
            bilan[nom][0] += 1
        else:
            bilan[nom][1] += 1
    for nom, (j_, f, na) in sorted(bilan.items()):
        print(f"{nom:40s} juste {j_:5d}  faux {f:5d}  non prédit {na:5d}")
