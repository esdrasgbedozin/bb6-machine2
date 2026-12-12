"""Simulateur de machines de Turing à 2 symboles, en notation standard (bbchallenge).

Notation : une machine à n états A, B, C, ... s'écrit en n blocs séparés par « _ », un par
état ; chaque bloc donne la transition sur 0 puis sur 1, sous la forme symbole écrit (0 ou
1), direction (L ou R), état suivant (A..F, ou Z pour l'arrêt). « --- » est une transition
non définie : la machine s'arrête si elle l'atteint.

Convention de comptage (celle des champions BB(4) : 107 pas et 13 uns, BB(5) : 47 176 870 pas
et 4 098 uns) : la transition d'arrêt compte pour un pas, et le symbole qu'elle écrit compte.
Une transition « --- » atteinte compte de même pour un pas qui écrit 1 (convention habituelle
pour remplir une transition d'arrêt) ; le simulateur le signale.

Ruban vide (tout à 0), départ dans l'état A. Le ruban est un tableau d'octets qui s'agrandit
de part et d'autre si besoin.

Usage :
    python3 bb6/simulateur.py MACHINE [--limite N]
"""

import argparse
import sys

LETTRES = "ABCDEFGHIJKLMNOPQRSTUVWXY"


def lire_machine(texte):
    """Liste par état de deux transitions (écrit, déplacement, état suivant ou None) ;
    une transition non définie vaut None."""
    machine = []
    for bloc in texte.strip().split("_"):
        if len(bloc) != 6:
            raise ValueError(f"bloc invalide : {bloc!r}")
        etat = []
        for t in (bloc[:3], bloc[3:]):
            if t == "---":
                etat.append(None)
                continue
            ecrit, sens, suivant = t
            if (
                ecrit not in "01"
                or sens not in "LR"
                or not (suivant == "Z" or suivant in LETTRES)
            ):
                raise ValueError(f"transition invalide : {t!r}")
            etat.append(
                (
                    int(ecrit),
                    1 if sens == "R" else -1,
                    None if suivant == "Z" else LETTRES.index(suivant),
                )
            )
        machine.append(etat)
    for etat in machine:
        for t in etat:
            if t and t[2] is not None and t[2] >= len(machine):
                raise ValueError(f"état inexistant dans {texte!r}")
    return machine


class Resultat:
    def __init__(self, arretee, pas, uns, non_definie=False):
        self.arretee, self.pas, self.uns, self.non_definie = (
            arretee,
            pas,
            uns,
            non_definie,
        )

    def __str__(self):
        if not self.arretee:
            return f"pas arrêtée après {self.pas} pas"
        detail = (
            " (transition non définie atteinte, comptée comme un pas qui écrit 1)"
            if self.non_definie
            else ""
        )
        return f"arrêtée en {self.pas} pas, {self.uns} symboles 1{detail}"


def simuler(texte, limite=None):
    machine = lire_machine(texte)
    # table aplatie : indice 2 * état + symbole lu -> (écrit, déplacement, état suivant)
    table = [t for etat in machine for t in etat]
    taille = 1 << 12
    ruban = bytearray(taille)
    tete, etat, pas = taille // 2, 0, 0
    while limite is None or pas < limite:
        t = table[2 * etat + ruban[tete]]
        pas += 1
        if t is None:  # transition non définie : arrêt, compté comme écrire 1
            ruban[tete] = 1
            return Resultat(True, pas, sum(ruban), non_definie=True)
        ecrit, deplacement, suivant = t
        ruban[tete] = ecrit
        if suivant is None:
            return Resultat(True, pas, sum(ruban))
        etat = suivant
        tete += deplacement
        if tete < 0 or tete >= len(ruban):  # agrandir le ruban des deux côtés
            ajout = len(ruban)
            ruban = bytearray(ajout) + ruban + bytearray(ajout)
            tete += ajout
    return Resultat(False, pas, sum(ruban))


def simuler_trace(texte, limite, intervalle):
    """Comme simuler, avec un relevé tous les « intervalle » pas : (pas, case la plus à gauche
    visitée, case la plus à droite visitée, position de la tête), positions relatives au départ."""
    machine = lire_machine(texte)
    table = [t for etat in machine for t in etat]
    taille = 1 << 12
    ruban = bytearray(taille)
    origine = tete = taille // 2
    gauche = droite = tete
    etat, pas, trace = 0, 0, []
    prochain = intervalle
    while pas < limite:
        t = table[2 * etat + ruban[tete]]
        pas += 1
        if t is None:
            ruban[tete] = 1
            return Resultat(True, pas, sum(ruban), non_definie=True), trace
        ecrit, deplacement, suivant = t
        ruban[tete] = ecrit
        if suivant is None:
            return Resultat(True, pas, sum(ruban)), trace
        etat = suivant
        tete += deplacement
        if tete < gauche:
            gauche = tete
        elif tete > droite:
            droite = tete
        if tete < 0 or tete >= len(ruban):
            ajout = len(ruban)
            ruban = bytearray(ajout) + ruban + bytearray(ajout)
            tete += ajout
            origine += ajout
            gauche += ajout
            droite += ajout
        if pas == prochain:
            trace.append((pas, gauche - origine, droite - origine, tete - origine))
            prochain += intervalle
    return Resultat(False, pas, sum(ruban)), trace


def main(arguments):
    parseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parseur.add_argument("machine")
    parseur.add_argument("--limite", type=int, help="nombre de pas au plus")
    args = parseur.parse_args(arguments)
    print(simuler(args.machine, args.limite))


if __name__ == "__main__":
    main(sys.argv[1:])
