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

484 statements, 38 files (`rocq/`), each checked "Closed under the global context" by `Print Assumptions`
(`rocq/Axiomes.v`). Among them: the levels and their closure; the "almost in the mould" family closed in one passage
for any mark; the dive through any wall of the wall grammar; the bottoms (frozen list, real bottom, the blank-tape
computation, the blank tape with an obstacle); the wake-up of a frozen list; the first domino (386 steps from the blank
tape); the passage arrow except one corner case.

The final theorem `machine2_ne_s_arrete_pas : ~ halts tm c0` (`rocq/Assemblage.v`) is proved with busycoq's
`progress_nonhalt` **from four named hypotheses** (passage, collision, dive, junction). It is therefore not yet a
proof of non-halting.

## What blocks

The invariant on the right context (`Ctx` in `rocq/Assemblage.v`) is too wide: the exhaustive test below finds short
configurations of the invariant that halt, so the four hypotheses cannot all hold as stated. Successive tightenings,
each checked against the 44,981 contexts of the real trajectory (passages 2 to 6) and the exhaustive test (774 short
counters, every context up to a given length, 4,000 steps):

| context grammar | real contexts accepted | halts, contexts up to 34 cells | up to 40 cells |
|---|---|---|---|
| current `Ctx` | 44,981 | thousands | |
| context built from the history of the tape | 44,981 | 7,736 | |
| + only three dead tails | 44,981 | 5 | |
| + dead tails only at the bottom of a cascade, frozen lists without two consecutive empty blocks | 44,977 | **0** | **17** |

Observed laws used above: on the real trajectory a dying level leaves only three dead tails (`1^3 0 1^6`,
`1^12 0 1^2`, `1^6 0 1^7`), always at the bottom of a cascade of debris `... 1^6 0^126 1^6 0^30 1^6 0^6 [tail]`; these
are exactly the vestiges `1^(3a) 0 1^c'` of F8 (`docs/CARTE.md`). Part of this law is proved: when a frozen list with
tail offset cF and j = 0 wakes up and its list dies as `[1, 0]` with tail T0, the bottom leaves exactly the vestige of
cF (`rocq/BudgetPetit.v` `reveil_p_10_6`, `rocq/VestigeF8.v` `reveil_p_10_7`, `reveil_p_10_2`, `reveil_p_10_vestige`).
Not proved: that every dead tail of the context arises this way (the general end-of-level lemma `FondReel.reste_queue`
allows any `0 1^(3j') 0 1^c'`). Each lengthening of the test has revealed new halting
configurations (at 40 cells: short frozen lists in front of several counters), so a context law that is both safe and
provable is still missing. See `docs/SQUELETTE.md` (what remains, with risk and cost) and `docs/CARTE.md` (map of the
proof).

## Build

Requirements: Rocq/Coq 8.20.1 (opam), git.

```sh
git clone --recursive <this repository>
cd <repository>/rocq
./build.sh                      # or: COQC="opam exec --switch=<switch> -- coqc" ./build.sh
```

`busycoq/` is a git submodule pinned to commit `69c20cb` of https://github.com/ccz181078/busycoq (branch BB6); the
build compiles the 17 busycoq files the development uses, then the 38 files of `rocq/`. About 3 minutes.

## Exhaustive halting test of the invariant (`invariant/enum/`)

```sh
cd invariant/enum
cc -O2 -o arrets arrets.c
python3 generer.py 22 0 tous          # short counters and contexts of the grammar
./arrets compteurs.txt contextes.txt 4000 0 1 > halts.txt   # one line per halting configuration
```

Control: `python3 generer.py 22 0 deux` then `./arrets ...` must report exactly 66 halts (2 counters, current grammar).
Expected for a correct invariant: zero halts. Details in `invariant/enum/README.md`.

## Exact simulator (`sim/`)

`sim/hybride2.py` (the wall as a number, exact passages) and `sim/passages2.py` (replay of passages 2 to 6). Python 3,
standard library only.

## Author and license

GBEDOZIN, Ozias Esdras (independent researcher), with AI assistance (Claude, Anthropic). MIT license (`LICENSE`).
busycoq is distributed under its own MIT license (`busycoq/LICENSE`, `busycoq/LICENSE-LibTactics`).
