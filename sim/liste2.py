"""Machine 2 : la liste à droite du mur, dans la notation de la page de ZohuODoVsO, à chaque
record à droite en état B. Bloc « 1^(3k) 0 » = k ; « 0 » isolé = bloc vide (k = 0) ; queue
« 1^(6+3j) » = Tj. Le mur est la plus longue suite de 1 du ruban."""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from simulateur import lire_machine  # noqa: E402

MACHINE = "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC"
TABLE = [t for e in lire_machine(MACHINE) for t in e]


def notation(apres_mur):
    """Au retour au mur : « 0 », un premier bloc de 3k + 1 uns (marque), puis des blocs de 3k uns
    séparés par un 0 (« 0 0 » = bloc vide), puis la queue 1^(6 + 3j). Renvoie (premier k, liste
    des k, j) ou None."""
    if not apres_mur.startswith("0"):
        return None
    morceaux = apres_mur[1:].split("0")
    *blocs, queue = morceaux
    if not blocs or len(blocs[0]) % 3 != 1 or len(queue) < 6 or (len(queue) - 6) % 3:
        return None
    if any(len(b) % 3 for b in blocs[1:]):
        return None
    return (len(blocs[0]) - 1) // 3, [len(b) // 3 for b in blocs[1:]], (len(queue) - 6) // 3


def visites(pas_max, pas_min=1):
    """Instantanés au retour de la tête au mur : la tête arrive (vers la gauche) sur un 0 dont les
    100 cases à gauche sont des 1. Renvoie (pas, état, longueur du mur, notation de la liste)."""
    ruban, tete, etat = {}, 0, 0
    sortie = []
    for pas in range(1, pas_max + 1):
        ec, dep, sui = TABLE[2 * etat + ruban.get(tete, 0)]
        ruban[tete] = ec
        etat, tete = sui, tete + dep
        if (pas >= pas_min and dep == -1 and ruban.get(tete, 0) == 0 and ruban.get(tete - 1, 0) == 1
                and all(ruban.get(tete - 1 - j, 0) == 1 for j in range(100))):
            mur = 0
            while ruban.get(tete - 1 - mur, 0) == 1:
                mur += 1
            droite = max(ruban)
            sortie.append((pas, "ABCDEF"[etat], mur,
                           notation("".join(str(ruban.get(x, 0)) for x in range(tete, droite + 1)).rstrip("0"))))
    return sortie
