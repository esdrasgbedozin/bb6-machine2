# Test permanent : l'invariant ne contient aucune configuration courte qui mène à un arrêt

Décision d'Esdras (12 décembre 2026) : à chaque changement de l'invariant (Ctx, Gauche, listes), relancer ce test.

1. `python3 generer.py LMAX RESSERRE [tous|deux]` : écrit `compteurs.txt` (compteurs courts de la grammaire) et
   `contextes.txt` (contextes `0^n w` de la grammaire, au plus LMAX cases ; RESSERRE = 1 applique `inv3.MOTIF`).
2. `cc -O2 -o arrets arrets.c` puis `./arrets compteurs.txt contextes.txt 4000 i 4 > arrets-i.txt` pour i = 0 à 3
   (4 cœurs). Chaque ligne de sortie est un arrêt : indice du compteur, indice du contexte, pas.
3. Attendu : zéro arrêt. Contrôle du programme : ancienne grammaire, 2 compteurs (`deux`), LMAX = 22 : 66 arrêts.

À adapter quand Ctx deviendra un lien entre le compteur et le contexte (les contextes dépendront du compteur).
