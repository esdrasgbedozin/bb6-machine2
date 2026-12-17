# BB(6) holdout `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`: partial Rocq proof of non-halting

Work in progress. This repository contains a Rocq (Coq) development towards a proof that this 6-state, 2-symbol Turing
machine does not halt from the blank tape, an exact accelerated simulator, and an exhaustive test of the invariant.
The documents (`docs/`, `invariant/enum/README.md`) are in English; the comments in the code (Rocq and Python) are still in French.

## The machine in one paragraph

A counter with levels. At each return to the left wall the tape reads: a wall of ones, a mark `1111`, a list of
digits (blocks `0 1^(3b)`), a tail `0 1^(c+3j)` with three offsets c = 6, 7, 2. Each passage applies one local rule
and the wall grows by 3 cells. When the list starts with an empty block the head dives and eats the wall down to a
bottom, where a frozen list is redeployed. On the blank tape the bottom is a fixed computation of 41 380 steps. When a
counter hits an old frozen list, the list wakes up in one passage and restarts on a fresh wall. The exact simulator
reproduces the trajectory up to about 5.8e61 steps (first return of passage 6).

## What is proved (no `Admitted`, no axiom)

639 statements, 46 files (`rocq/`), each checked "Closed under the global context" by `Print Assumptions`
(`rocq/Axiomes.v`). Among them: the levels and their closure; the "almost in the mould" family closed in one passage
for any mark; the dive through any wall of the wall grammar; the bottoms (frozen list, real bottom, the blank-tape
computation, the blank tape with an obstacle); the wake-up of a frozen list; the first domino (386 steps from the blank
tape); the passage arrow except one corner case. New since 12 December (status on 17 December 2026):
- `rocq/CtxNaissance.v`: the right context defined by the history of the tape (`Atteint`: the reachable counters,
  an inductive predicate whose constructors are the proved mechanisms; `ResteN`: what a dying level leaves; `CtxN`),
  with `CtxN_Ctx` (the new context implies the old `Ctx`, so every earlier lemma applies).
- `rocq/LoiMauvais.v`: the counter `[1]` with tail T1 at offset 7 or 2 is not reachable (`pas_atteint_1_7`).
- `rocq/DebutMotif.v`: the motif `1^6 0 0 1^6 0 1^7` of the context is born at the start (fixed computation, 2 687 steps).
- `rocq/LoiZeros.v` to `rocq/LoiZeros3.v`: the zeros law. A passage whose bottom rule is A consumes exactly 4 zeros of
  the right context, rule C none (`chaineAC_g`); the law is stated on the longest reading of a return
  (`LectureLongue`, `longue_4`, `longue_unique`), and the arrows are proved to produce that reading. The context with
  at least 8 zeros after every leftover (`CtxN8`) implies the old context, and the 8 zeros are passed on by the three
  ways a level dies (empty block, vestige, dead remontée: `mort_bloc_vide_ctx8`, `mort_vestige_ctx8`,
  `mort_remontee_ctx8`).
- `rocq/Naissance2310.v`: the fixed start `[2;3;1;0]` of the blank tape with an obstacle (11 passages, 8 of rule A).

The final theorem `machine2_ne_s_arrete_pas : ~ halts tm c0` (`rocq/Assemblage.v`) is proved with busycoq's
`progress_nonhalt` **from four named hypotheses** (passage, collision, dive, junction). It is therefore not yet a
proof of non-halting.

## Where it stands, and what blocks

Until 16 December the invariant on the right context was too wide: an exhaustive test found short configurations of
the invariant that halt. With the context built from the history (`CtxN8`) and the zeros law (at least 8 zeros in
front of a dying counter), the exhaustive test (772 short counters, every context up to the given length, 4,000
steps) finds **no halting configuration up to 44, 48 and 56 cells**, and all **44,981 contexts of the real trajectory**
(passages 2 to 6) are accepted. On the real trajectory, all 280 deaths of passages 2 to 6 have at least 8 zeros
(at least 10) in front of the dying counter, read by its longest reading.

What remains, as named hypotheses (Rocq `Definition`s of type `Prop`, never assumed globally):
- `LoiZeros3`, reduced to the birth budget `Naissance8b`: a level that will die is born with at least 8 + 4a zeros
  (a = its passages of rule A). Proved for a level in front of the blank tape (`niveau_vide`) and for the three fixed
  starts of the blank tape with an obstacle, given their birth budget. Not proved: levels that die at birth (measured:
  at least 30 zeros) and the long levels born from a passage (measured: 12 of 12).
- The four arrows of `rocq/Assemblage.v`, to be restated on the new invariant (`CtxN8`, `Atteint8`).

The test at 48 cells is in `invariant/ctxn8/` (see "Exhaustive halting test of the new context" below; the longer
lengths use the same generator with 44 or 56 instead of 48). See
`docs/SQUELETTE.md` (what remains) and `docs/CARTE.md` (map of the proof); both describe the state on 12 December.

## Build

Requirements: Rocq/Coq 8.20.1 (opam), git.

```sh
git clone --recursive <this repository>
cd <repository>/rocq
./build.sh                      # or: COQC="opam exec --switch=<switch> -- coqc" ./build.sh
```

`busycoq/` is a git submodule pinned to commit `69c20cb` of https://github.com/ccz181078/busycoq (branch BB6); the
build compiles the 17 busycoq files the development uses, then the 46 files of `rocq/`. About 8 minutes.

## Exhaustive halting test of the invariant (`invariant/enum/`)

```sh
cd invariant/enum
cc -O2 -o arrets arrets.c
python3 generer.py 22 0 tous          # short counters and contexts of the grammar
./arrets compteurs.txt contextes.txt 4000 0 1 > halts.txt   # one line per halting configuration
```

Control: `python3 generer.py 22 0 deux` then `./arrets ...` must report exactly 66 halts (2 counters, current grammar).
Expected for a correct invariant: zero halts. Details in `invariant/enum/README.md`.

## Exhaustive halting test of the new context (`invariant/ctxn8/`)

```sh
cd invariant/ctxn8
./test48.sh      # compiles arrets.c, generates the CtxN8 contexts up to 48 cells, runs the 772 counters
```

Expected output: `configurations 4742396 arrets 0` (6,143 contexts, 4,000 steps each, about one minute on 4 cores).
`naissance8.py` builds the contexts from the strata of the history-built context (`rocq/LoiZeros.v`: `ResteC`,
`CtxNW8`), `compteurs-nonmauvais.txt` holds the 772 short counters (the 774 of `invariant/enum/` minus the two
proved unreachable in `rocq/LoiMauvais.v`; names in `compteurs-nonmauvais-noms.txt`), `arrets.c` runs the real machine.
Python 3, standard library only.

## Exact simulator (`sim/`)

`sim/hybride2.py` (the wall as a number, exact passages) and `sim/passages2.py` (replay of passages 2 to 6). Python 3,
standard library only.

## Author and license

GBEDOZIN, Ozias Esdras (independent researcher), with AI assistance (Claude, Anthropic). MIT license (`LICENSE`).
busycoq is distributed under its own MIT license (`busycoq/LICENSE`, `busycoq/LICENSE-LibTactics`).
