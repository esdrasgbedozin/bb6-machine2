"""Petit moteur d'expressions régulières sans retour arrière (automate de Thompson simulé par ensembles d'états) :
temps linéaire en la longueur du mot, quelle que soit l'expression. Syntaxe : concaténation, |, *, +, ?, groupes
(...). Les espaces sont ignorés. Alphabet : tout caractère autre que ()|*+? et l'espace."""


class Expr:
    def __init__(self, motif):
        self.s = motif.replace(" ", "").replace("\n", "")
        self.i = 0
        self.trans = []  # trans[q] = liste de (caractère ou None, q')
        debut, fin = self._alt()
        if self.i != len(self.s):
            raise ValueError(f"motif mal formé près de la position {self.i} : {self.s[self.i:self.i + 20]}")
        self.debut, self.fin = debut, fin
        self._eps = [None] * len(self.trans)

    def _etat(self):
        self.trans.append([])
        return len(self.trans) - 1

    def _alt(self):
        d, f = self._cat()
        while self.i < len(self.s) and self.s[self.i] == "|":
            self.i += 1
            d2, f2 = self._cat()
            nd, nf = self._etat(), self._etat()
            self.trans[nd] += [(None, d), (None, d2)]
            self.trans[f].append((None, nf))
            self.trans[f2].append((None, nf))
            d, f = nd, nf
        return d, f

    def _cat(self):
        d = f = self._etat()
        while self.i < len(self.s) and self.s[self.i] not in "|)":
            d2, f2 = self._post()
            self.trans[f].append((None, d2))
            f = f2
        return d, f

    def _post(self):
        d, f = self._atome()
        while self.i < len(self.s) and self.s[self.i] in "*+?":
            op = self.s[self.i]
            self.i += 1
            nd, nf = self._etat(), self._etat()
            self.trans[nd].append((None, d))
            self.trans[f].append((None, nf))
            if op in "*?":
                self.trans[nd].append((None, nf))
            if op in "*+":
                self.trans[f].append((None, d))
            d, f = nd, nf
        return d, f

    def _atome(self):
        c = self.s[self.i]
        if c == "(":
            self.i += 1
            d, f = self._alt()
            if self.s[self.i] != ")":
                raise ValueError("parenthèse non fermée")
            self.i += 1
            return d, f
        self.i += 1
        d, f = self._etat(), self._etat()
        self.trans[d].append((c, f))
        return d, f

    def _fermeture(self, etats):
        pile, vus = list(etats), set(etats)
        while pile:
            q = pile.pop()
            for c, q2 in self.trans[q]:
                if c is None and q2 not in vus:
                    vus.add(q2)
                    pile.append(q2)
        return vus

    def initial(self):
        if not hasattr(self, "_init"):
            self._init = frozenset(self._fermeture([self.debut]))
            self._dfa = {}
        return self._init

    def avancer(self, cour, ch):
        """Transition de l'automate déterminisé à la volée (mémoire des ensembles d'états déjà vus)."""
        cle = (cour, ch)
        r = self._dfa.get(cle)
        if r is None:
            suiv = [q2 for q in cour for c, q2 in self.trans[q] if c == ch]
            r = frozenset(self._fermeture(suiv)) if suiv else frozenset()
            if len(self._dfa) > 2_000_000:
                self._dfa.clear()
            self._dfa[cle] = r
        return r

    def accepte(self, mot):
        cour = self.initial()
        for ch in mot:
            cour = self.avancer(cour, ch)
            if not cour:
                return False
        return self.fin in cour

    def plus_long_prefixe(self, mot):
        """Longueur du plus long préfixe accepté (-1 si aucun), et position du premier échec."""
        cour = self._fermeture([self.debut])
        meilleur = 0 if self.fin in cour else -1
        for i, ch in enumerate(mot):
            suiv = [q2 for q in cour for c, q2 in self.trans[q] if c == ch]
            if not suiv:
                return meilleur, i
            cour = self._fermeture(suiv)
            if self.fin in cour:
                meilleur = i + 1
        return meilleur, len(mot)


def etats_apres(expr, mot, depart=None):
    """Ensemble d'états après lecture de mot (depuis depart, ou le début) ; frozenset vide si bloqué."""
    cour = depart if depart is not None else expr.initial()
    for ch in mot:
        cour = expr.avancer(cour, ch)
        if not cour:
            return cour
    return cour
