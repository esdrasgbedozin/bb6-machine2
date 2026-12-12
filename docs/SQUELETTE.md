# Skeleton of the final theorem (F17): the exact list of what remains (status on 12 December 2026)

Rocq file: `Assemblage.v`. It compiles with the whole chain: **484 "Closed under the global context" out of 484**,
no `Admitted`, no axiom (status on 12 December 2026; the dated notes below record how the list evolved since
11 December).

**Status on 12 December 2026.** The final theorem is proved from 4 hypotheses (passage, collision, dive, junction).
The passage is proved except one corner case (`Passage.v`). The main blocker is the invariant itself: the right
context `Ctx` admits short configurations that halt (exhaustive test, `invariant/enum/`), so it must be narrowed
before the remaining hypotheses can be proved; see the section "What blocks" of the root `README.md`.

**What is proved in this file**: the final theorem `machine2_ne_s_arrete_pas : ~ halts tm c0` (machine 2
never halts from the blank tape), by busycoq's `progress_nonhalt`, **from 4 hypotheses** (11 December, evening: `Budget` removed; `Ctx` and
`Plongee` written in Rocq; first domino proved by fixed computation) written as premises. `Print Assumptions` shows it: the missing pieces are premises of the
theorem, not axioms. The decision of the 14th can therefore be made on this list, and nothing else.

## The invariant in Rocq

- `Gauche W` (inductive, **written**): the blank tape, then `MurK` pieces (111, `mur_k m`, `mur_pont m`) and
  wake-up layers (`mur_reveil_m`, law D_m, 8 regular cases). The wall of Phi is in it (`Gauche_pieces_111`).
- `InvCompteur`: a return to the wall `retour_k W (k+1) c L j n R` with `Gauche W`, offset 6, 7 or 2,
  list PS0, at least 4 zeros, `Ctx R`.
- `InvRemontee`: an ascent counter with an empty tail on `Gauche W`, at least 4 zeros, `Ctx R`.
- `Collision`: a counter at 3 zeros or fewer from an obstacle (intermediate state).
- `P = Inv or Collision or Plongee`: the predicate of the induction.

## The 3 predicates still to be written in Rocq

| Predicate | What it is | Where it is already described |
|---|---|---|
| `Ctx` | the right context: the stack of dead levels rewritten in place | INVARIANT.md section 7, grammar `CONTEXTE3B` (bench: 45,400 real returns out of 45,400) |
| ~~`Budget`~~ (removed on 11 December, evening) | the budget rule of the layers, replaced by the analysis according to p in the junction | `couche-jeune.md` (bench file, not included): the "artificial" configurations were blocking only because of this rule; without it, they come back into the invariant |
| `Plongee` | the dive starts and the entry of Phi | `FondReel.DebutPlongee`, `FondReel2.DebutComplet` (already in Rocq, to be connected to `Gauche`) |

## The 5 hypotheses (one per arrow)

| Hypothesis | Arrow | Already proved | Still to prove |
|---|---|---|---|
| `H_F16_premier_domino` | blank tape -> first state of the invariant | nothing (but `Phi.v` shows the method: fixed computation) | the fixed computation up to the first return into the invariant |
| `H_F18_passage` | a passage | the list: `FermetureK.fermeture_k`, `fermeture_pm_complete` (without exception) | `Gauche` preserved by a piece, `Ctx` unchanged, exit into `Collision` when fewer than 4 zeros remain |
| `H_collision` | a collision | regular wake-ups with arbitrary marks (`ReveilIrregulier.reveil_k_m`), c = 6 remnant (`Collision6`), vestige (`VestigeF8`), c = 2 gap 0 absorption | c = 7 and c = 2 remnants (F7), births of c = 2 (F10), absorption phase of the irregular cases of F22, lists with rule C or without a passage, link with `Ctx` |
| `H_plongee` | a dive | dive through `MurK` (`PlongeeK.plongee_murk`), bottoms on the regular layers (`ReveilGeneral.fond_*`, `BudgetPetit.fond_plein_exact`), Phi (`Phi.phi`) | layers D_m (m different from 2), c = 7 and c = 2 in general, the 220 zeros of Phi at every dive down to the blank tape, the writing of `Plongee` |
| `H_F5_remontee` | the junction | c = 6 with p >= 5 (`Budget.fond_jonction_reveil_6_pm`), small p (`BudgetPetit`), young covered layer c = 6: exact bottom with 3p + 5 zeros and first junction step towards a return of shape `InvCompteur` (`CoucheJeune.fond_couche_jeune_6`, `couche_jeune_6_retour`, `jonction_couche_jeune_6`), complete junction for p >= 4 (`couche_jeune_6_totale`), c = 2 gap 2 (`fond_jonction_couche_jeune_2_2`) | c = 7 and c = 2 layers, c = 6 gap 2 or 3 with tail 0, young covered layers (p < 5) |

## Reading for the decision of the 14th

- The structure of the proof is closed: there is no other piece than these 8 (3 predicates, 5 hypotheses), and each
  has a precise statement.
- The bulk of the remaining work is in `H_collision` (several families of collisions) and in writing `Ctx`
  in Rocq, then in the preservation proofs (`Gauche`, `Ctx`) along each arrow.
- This skeleton does not yet say whether the invariant is the right one: the question of the 4 "artificial" configurations
  (property of the real histories to be added, remark of 11 December) remains open.

## Risk and cost of each piece (11 December 2026, estimate, to be discussed on the 14th)

Risk: can an exception or a false invariant still hide there? Cost: sessions (hard design, about 2 h each)
and sessions (routine). Past cost estimates have been too optimistic: each session so far has opened one or two
sub-cases.

| Piece | Risk | Why | Estimated cost |
|---|---|---|---|
| **Young covered layers** (p < 5 pieces `111` above a layer, covered by a wake-up): budget rule removed; the case is in `H_F5_remontee` | **low** (11 December, evening) | proved for c = 6 (`CoucheJeune.v`: exact bottom with **3p + 5** zeros, and not 3p + 2, first junction step; exact bench 1,440 out of 1,440) and c = 2 gap 2; remaining: the `Ctx`/`Gauche` link of the obtained return, p = 0 when fewer than 4 zeros remain (collision), c = 7 (second bottom), layers D_m | routine 1 to 2, hard design 0 to 1 |
| 220 zeros of Phi at every dive down to the blank tape (`H_plongee`): replaced by the "Phi with an obstacle" row above for the 145 entries with fewer than 220 zeros | **high** | `Budget.v` showed that simple counting does not loop (the next round meets the debris); real layers rest on the wall of 24 of Phi; the first bottom with a remnant is proved, not the general case | hard design 2, routine 1 |
| **Phi with an obstacle** (family of `H_plongee`, 11 December): entry on the blank tape with fewer than 220 zeros before a frozen list or debris | **low** (12 December) | proved (`PhiObstacle.v`): 12 zeros read then return `[2; 0]` c = 2 (every N >= 13 with `Ctx`, 63 real entries), 8 zeros and the real frozen list then return `[2; 3; 1; 0]` c = 2 (82 entries); returns into `Inv` (or `Collision` for N = 13 to 15). Remaining: the link from a general `Plongee` state to the entry (crossing of an arbitrary `Gauche` wall, debris read as `Ctx`), N = 9 to 12 and an arbitrary obstacle at fewer than 12 cells (never seen), general law at N = 8 (seen on 50 lists, not proved) | hard design 0 to 1, routine 1 |
| `Ctx` in Rocq, and its preservation along the arrows | **medium** | exact grammar on reality, but widened by hand for the collision steps; the preservation proofs may reveal forgotten shapes | hard design 1, routine 2 |
| c = 7 and c = 2 collisions: remnants (F7), births of c = 2 (F10), absorption phase of the irregular cases of F22 | **medium** | these are not copies of c = 6: the irregular cases (c = 7 and even gap, c = 2 and gap 1) go through an absorption then a wake-up against a different mark (law D_m), the births of c = 2 give lists outside the PS family (five empty blocks read literally), and the only layer outside the grammar on the bench (seed 82) comes from the case c = 7 even gap | hard design 2, routine 2 |
| Bottoms and junction on the c = 7 and c = 2 layers (`H_plongee`, `H_F5_remontee`) | medium to low | the second bottom of c = 7 (7 zeros before `1^7`) comes back into the invariant on the bench (72 cases out of 72), but is not proved; c = 2 gap 2 is proved (shape of FondReel3) | hard design 1, routine 1 |
| Lists with rule C or without a passage at the time of a collision | low to medium | shapes of the map (F19, F21); bench: no exit | routine 1 |
| `Plongee` in Rocq (connect `DebutComplet` to `Gauche`) | low | definitions already in Rocq | routine 1 |
| `H_F18_passage`: `Gauche` and `Ctx` preserved by a passage | low | the list is proved without exception; what remains is the bookkeeping of the pieces | routine 2 |
| `H_F16_premier_domino` | low | fixed computation, like Phi | routine 1 |
| Assembly (connect the existing lemmas to the 5 hypotheses) | low | mechanical, but long | routine 2 |

**Estimated total** (with "Phi with an obstacle"): about 10 sessions (hard design) and 14 sessions (routine), not counting the sub-cases that will appear.

**Disagreement with an earlier assessment of c = 7 and c = 2**: low risk for the bottoms and the junction (copies of c = 6, and
the bench is clean), but **medium risk for the collisions**: this is where the irregular case outside the
grammar (c = 7, even gap), the law D_m and the lists outside PS of the births of c = 2 came from.


## Update of 11 December, evening

- **`Ctx` written in Rocq** (`Assemblage.v`: `Queue`, `Image`, `Reste`, `CtxW`, `Ctx n R`), transcription of the grammar
  `CONTEXTE3B`. **Python mirror** transcribed constructor by constructor (`bb6/invariant/budget/ctx_miroir.py` (bench file, not included)):
  same answer as the bench grammar on the 32,767 words of length 0 to 14 (accepted and rejected), and on all the
  real returns of passages 2 to 6 (all accepted).
- **`Plongee` written in Rocq**: the head on top of a `Gauche` wall, a right tape `FondReel2.DebutComplet` (front,
  debris, remainder of the dead counter, or junction exit), offset allowed, context `Ctx`. `DebutComplet` had already been
  compared to the bench (55 real dive starts out of 55, `bb6/fond/README.md` (bench file, not included)).
- **First domino proved** (`premier_retour`, fixed computation of 386 steps from the blank tape; `premier_domino`: this return
  is in the invariant: wall of 3 ones, list [3; 0], tail T0 with offset 6, blank tape afterwards). The hypothesis
  `H_F16_premier_domino` disappears.
- Chain recompiled: 434 "Closed under the global context" out of 434; the final theorem now has only **4 hypotheses**
  (`H_F18_passage`, `H_collision`, `H_plongee`, `H_F5_remontee`). No hypothesis weakened: the predicates were
  made concrete, and the invariant lost only the budget rule (decision: analysis according to p in the junction).

- **11 December, evening**: `CoucheJeune.v`
  (17 statements; independent recompilation: 451 "Closed" out of 451). The bottom on a young covered layer has **3p + 5 zeros**
  (the piece `111` placed by the covering wake-up stays on the wall). Correction of `Assemblage.Collision` following a review
  remark: context read with at least one zero in front (`Ctx (S g) R`), which widens `Collision` (collision hypothesis
  more demanding, not weaker). To do: the preservation lemmas of `Ctx` along the arrows (the same
  remark also applies to the consumption of zeros).

- **12 December**: `PhiObstacle.v` (26 statements; independent recompilation: 463 "Closed"
  out of 463). The computation from the blank tape reads only 12 zeros (or the real frozen list and 4 zeros) before the first
  return: general statements in the rest of the tape. Also `Ctx_moins_k` (remove leading zeros while keeping at
  least 2) and `Ctx_reste`, useful for the next step (passage). `PhiObstacle.v` is compiled after `Assemblage.v` (it
  uses `Inv`), without modifying `Assemblage.v`.

- **12 December, bench and proof work**: **`Assemblage.Inv` contains configurations that halt**
  (context ending with a tail `1^2`, a zero, an island `111`; e.g. `[3; 0]` c = 6, 4 zeros,
  `R = 1^4 0 1^7 0 1^2 0 1^3`, halt at step 335; pattern absent from the 44,981 real contexts; details
  `bb6/invariant/resultats/arbre-entree.md` (bench file, not included)). The 4 hypotheses cannot all be true with this `Ctx`: **to be
  tightened**. Risk of the row "`Ctx` in Rocq, and its preservation": **high**.
  Then `Passage.v` (18 statements, 475 "Closed" out of 475): `passage_P_coin` without hypothesis (the passage leads to
  Inv, Collision, Plongee or a "corner" c = 2, j = 0, 0 zeros before a dead tail `11`), `passage_P` = exact statement of
  `H_F18_passage` under the corner hypothesis; `Ctx_4_1` (removing 4 zeros keeps a context except before `0 0 11`). Remainder of the
  passage: the corner for the lists that do not end with x + 2, 0; to be redone on the tightened Ctx (same structure).

- **12 December ("history" track)**:
  `CtxHistoire.v` (9 statements; chain: 484 "Closed" out of 484) and `bb6/invariant/histoire/` (bench file, not included). Ctx defined by the history
  (strata: exact image of an eaten wall, remainder of a dead level, 4 zeros). Criteria: (1) definition: done;
  (3) real contexts: 44,981 out of 44,981 (variant without the 4 zeros; 123 rejected with them); (2) **safety: failure**,
  7,736 halts out of 236 million configurations (34 cells, 774 counters), all with a dead tail `11`
  (`0 0 11`, `111 0 11`); without a dead tail `11` (ablation): 20 halts, all with the counter `[1]` c = 7 j = 1 and
  5 zeros; (4) preservation: not measured. **What blocks**: the law that links the dead tail left by the death
  of a level (`FondReel.reste_queue`, `0 1^(3j') 0 1^c'`) to that level (reality: c' = 2 only with j' = 4,
  `1^12 0 11`), and a link between the counter `[1]` c = 7 j = 1 and its context. Risk of the `Ctx` row: **high**.
