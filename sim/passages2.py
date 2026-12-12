"""Machine 2 : enchaîne les passages de niveau avec le simulateur hybride exact (bb6/hybride2.py)
et relève, pour chacun : instants de la plongée (seuils de bb6/c/ruban2), case la plus profonde,
descentes (sauts de cycle vers la gauche, regroupés tant qu'aucune autre accélération ne les
sépare ; « au fond » = descente qui atteint un nouveau minimum du ruban), issue au bord droit
(mur de 101 cases collé à la liste au début du niveau suivant, ou mur plein), puis le premier
retour propre du niveau suivant (liste sans obstacle à droite) : pas, tête, marque, queue,
décalage, chiffres, et les murs du ruban (suites de 1 d'au moins 50 cases).
Une ligne JSON par passage dans SORTIE (fichier petit : quelques Ko par passage).
Usage : python3 bb6/passages2.py SORTIE NOMBRE_DE_PASSAGES [DUREE_MAX_SECONDES]"""

import json
import pickle
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import hybride2  # noqa: E402

INFINI = 10**10000


class Releveur(hybride2.Machine):
    def __init__(self):
        super().__init__()
        self.descentes = []  # [début pas, fin pas, position finale, cases mangées]
        self.en_descente = False
        self.arret = False

    def evenement_seuils(self):
        n = len(self.evenements)
        super().evenement_seuils()
        if len(self.evenements) > n and self.evenements[-1][0] == "plongée : fin":
            self.arret = True

    def essayer_cycle(self, ancien, pas_cible):
        t0, p0 = self.t, self.pas
        fait = super().essayer_cycle(ancien, pas_cible)
        if fait and self.t < t0:
            if self.en_descente and self.descentes:
                d = self.descentes[-1]
                d[1], d[2], d[3] = self.pas, self.t, d[3] + (t0 - self.t)
            else:
                self.descentes.append([p0, self.pas, self.t, t0 - self.t])
                self.en_descente = True
        return fait

    def pas_exact(self):
        dp = super().pas_exact()
        if self.en_descente and self.descentes and self.t < self.descentes[-1][2]:
            self.descentes[-1][2] = self.t
        return dp

    def accelerer(self, pas_cible):
        fait = super().accelerer(pas_cible)
        if fait:
            self.en_descente = False
        return fait

    def jusqua_fin_de_plongee(self, echeance=None):
        """Avance jusqu'à la fin de la prochaine plongée ; lève TimeoutError après l'échéance
        (heure absolue, vérifiée tous les 1 000 tours de boucle)."""
        self.arret = False
        tours = 0
        while not self.arret:
            tours += 1
            if echeance is not None and tours % 1_000 == 0 and time.time() > echeance:
                raise TimeoutError
            dp = self.pas_exact()
            if self.arret:
                break
            if dp == -1 and self.accelerer(INFINI):
                continue
            ancien = self.noter()
            if ancien is not None:
                self.essayer_cycle(ancien, INFINI)

    def premier_retour_propre(self, limite=10**8, serie=50):
        """Premier retour propre (liste sans obstacle à droite) à partir duquel les règles
        prédisent exactement les `serie` retours suivants (liste, queue, décalage, tête +3).
        Renvoie (lu, pas, tête, haut du mur, murs) relevés à ce retour-là, ou None."""
        debut = self.pas
        candidat, bons, prec = None, 0, None
        while self.pas - debut < limite:
            dp = self.pas_exact()
            if dp != -1 or self.etat != 0 or self.cur != 0 or not self.gauche:
                continue
            if self.gauche[-1][0] != 1 or self.gauche[-1][1] < 100:
                continue
            lu = self.lire_liste()
            if not lu or lu[6] is not None:
                candidat, bons, prec = None, 0, None
                continue
            if prec is not None:
                k0, L, j, r = prec[0][:4]
                _, L2, j2 = hybride2.predire(L, j)
                juste = (
                    k0 == 1
                    and L2 is not None
                    and lu[0] == 1
                    and lu[1] == L2
                    and lu[2] == j2
                    and lu[3] == r
                    and self.t - prec[1] == 3
                )
                if juste:
                    bons += 1
                else:
                    candidat, bons = None, 0
            if candidat is None:
                candidat = (
                    lu,
                    self.pas,
                    self.t,
                    list(self.gauche[-1]),
                    [n for s, n in self.gauche if s == 1 and n >= 50],
                )
                bons = 0
            if bons >= serie:
                return candidat
            prec = (lu, self.t)
        return None


def sci(x):
    s = str(abs(x))
    return ("-" if x < 0 else "") + (
        s if len(s) <= 6 else f"{s[0]}.{s[1:3]}e{len(s) - 1}"
    )


def main(sortie, nombre, duree_max, reprise=None):
    """reprise : (fichier .pkl d'un état sauvegardé après le passage K, K)."""
    if reprise:
        import __main__
        __main__.Releveur = Releveur  # les états sont sauvegardés sous ce nom
        with open(reprise[0], "rb") as f:
            m = pickle.load(f)
        premier = reprise[1]
    else:
        m = Releveur()
        premier = 1
    t0 = time.time()
    min_avant = min([0] + [e[2] for e in m.evenements if e[0] == "plongée : fin"])
    for k in range(premier, nombre + 1):
        nd = len(m.descentes)
        try:
            m.jusqua_fin_de_plongee(t0 + duree_max)
        except TimeoutError:
            with open(sortie, "a") as f:
                f.write(json.dumps({"passage": k + 1, "interrompu": f"durée maximale de {duree_max} s atteinte au pas {m.pas}"}, ensure_ascii=False) + "\n")
            print("durée maximale atteinte pendant le passage", k + 1, flush=True)
            break
        ev = [e for e in m.evenements if e[0] == "plongée : début"][-1]
        fin = m.evenements[-1]
        desc = m.descentes[nd:]
        fond, nouveaux = min_avant, 0
        for dsc in desc:
            if dsc[2] < fond:
                fond, nouveaux = dsc[2], nouveaux + 1
        min_avant = min(min_avant, fin[2])
        m.min_avant = min_avant
        res = m.premier_retour_propre()
        if res is None:
            ligne = {"passage": k + 1, "erreur": "pas de retour propre"}
        else:
            lu, pas_n, tete_n, haut, murs = res
            k0, L, j, r, cases, ns, trou = lu
            ligne = {
                "passage": k + 1,
                "plongée début pas": str(ev[1]),
                "tête au début": str(ev[2]),
                "plongée fin pas": str(fin[1]),
                "case la plus profonde": str(fin[2]),
                "descentes": len(desc),
                "descentes à un nouveau minimum": nouveaux,
                "descentes (cases mangées)": [sci(d[3]) for d in desc],
                "issue au bord droit": "débris + mur de 101"
                if haut == [1, 101]
                else f"mur plein ({sci(haut[1])})",
                "niveau suivant : pas": str(pas_n),
                "tête": str(tete_n),
                "marque": k0,
                "queue": j,
                "décalage": r,
                "chiffres": len(L),
                "liste": ",".join(map(str, L)),
                "murs (nombre)": len(murs),
                "murs (tailles, du bas vers le haut)": [sci(x) for x in murs],
                "secondes": round(time.time() - t0, 1),
            }
        with open(sortie, "a") as f:
            f.write(json.dumps(ligne, ensure_ascii=False) + "\n")
        print(f"passage {k + 1} relevé ({time.time() - t0:.0f} s)", flush=True)
        # sauvegarde de l'état (quelques Ko) pour reprendre ou diagnostiquer sans tout recalculer
        with open(f"{sortie}.etat-{k + 1}.pkl", "wb") as f:
            pickle.dump(m, f)
        if time.time() - t0 > duree_max:
            print("durée maximale atteinte", flush=True)
            break


if __name__ == "__main__":
    # reprise : ... --reprise ETAT.pkl K  (K = numéro du dernier passage relevé dans cet état, moins 1 ;
    # par exemple après le passage 6, K = 6 : la boucle reprend à k = 6, soit le passage 7)
    rep = None
    if "--reprise" in sys.argv:
        i = sys.argv.index("--reprise")
        rep = (sys.argv[i + 1], int(sys.argv[i + 2]))
        del sys.argv[i:i + 3]
    main(sys.argv[1], int(sys.argv[2]), float(sys.argv[3]) if len(sys.argv) > 3 else 3600, rep)
