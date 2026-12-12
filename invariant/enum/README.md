# Permanent test: the invariant contains no short configuration that leads to a halt

Rule (12 December 2026): at every change of the invariant (Ctx, Gauche, lists), rerun this test.

1. `python3 generer.py LMAX RESSERRE [tous|deux]`: writes `compteurs.txt` (short counters of the grammar) and
   `contextes.txt` (contexts `0^n w` of the grammar, at most LMAX cells; RESSERRE = 1 applies `inv3.MOTIF`).
2. `cc -O2 -o arrets arrets.c` then `./arrets compteurs.txt contextes.txt 4000 i 4 > arrets-i.txt` for i = 0 to 3
   (4 cores). Each output line is a halt: counter index, context index, step.
3. Expected: zero halts. Check of the program: old grammar, 2 counters (`deux`), LMAX = 22: 66 halts.

To be adapted when Ctx becomes a link between the counter and the context (the contexts will depend on the counter).
