# Global invariant of machine 2 (version 0, 10 December 2026)

Machine `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`. Goal: write the grammar of **all** the tape shapes at the
return to the wall, then test it in one block on the real machine, instead of discovering the exceptions one by one.

Exact tool: `invariant/inv.py` (parser, tested by `test_inv.py` (bench file, not included)), benches: `bb6/invariant/releve_reel.py` (bench file, not included)
(real trajectories, passages 2 to 6), `bb6/invariant/banc_fermeture.py` (bench file, not included) (generated configurations). Results: section 5.

## 1. The goal: a single induction

The final theorem `~ halts tm c0` will be obtained by `progress_nonhalt` (busycoq) with a predicate `Inv` on the
complete configurations such that:

1. the blank tape leads (fixed computation, first domino F16) to a configuration of `Inv`;
2. from every configuration of `Inv`, the machine reaches, in at least one step and without halting, a configuration of
   `Inv`.

The intermediate configurations (during a passage, a dive, a collision, Phi) do not need to be in
`Inv`: each arrow of the map goes from one return to the wall to another. `Inv` therefore contains only **returns to the wall**.

## 2. Shape of a return to the wall

State A, head on a 0; the tape reads `GAUCHE · [0] · DROITE` (GAUCHE = left, DROITE = right):

- **DROITE** = `1^(3k+1)` (mark k >= 1) · `blocks(L)` · tail · `0^n` · `R`, with two admitted readings:
  - **counter**: tail `0 1^(c + 3j)`, c in {6, 7, 2}, list L in `PS0` (`PM.v`; `PS0 L` = `PS L` or
    `L = 0 :: L'` with `PS L'`): this is `DefsK.retour_k W k c L j n R`;
  - **ascent counter with an empty tail** (at the bottom, map F5): mark 1, arbitrary L (frozen list redeployed),
    no tail: `B {{A}}> 0 1111 blocks(L) 0^n R`;
  - in both cases **n >= 4** zeros (or the blank tape afterwards). A return with fewer than 4 zeros before an obstacle
    is the start of a collision (F1z): it is not in `Inv`, the collision is an arrow (F7, F8, F10, F22).
- **GAUCHE** (read from the left edge, blank tape beyond, up to the head) is a word of the language

  `GAUCHE ::= PIECE* (REVEIL PIECE*)*`

  - `PIECE`: a piece of the grammar `FermetureK.MurK`, placed on what precedes:
    `111` (P111), `1 (110)^m 11` (`mur_k m`), `1 (110)^m 1110` (`mur_pont m`);
  - `REVEIL`: a wake-up layer (`ReveilGeneral.mur_reveil`), placed on a wall: `00`, a frozen list
    `rstack L'` (digits `1 (110)^v`, v >= 0, zero digit included), then `1 (110)^j` and the suffix of
    `debris_reveil` of the case (c, g):

    | (c, g) | suffix (read from left to right) |
    |---|---|
    | (6, 0) | `11` |
    | (6, 1) | `1110 11` |
    | (6, 2) | `1110 1110 110 11` |
    | (6, 3) | `1110 1110 1110 11` |
    | (7, 1) | `0 1110 11` (the inner `0 0`) |
    | (7, 3) | `1110 1110 0 1110 11` |
    | (2, 2) | `1^6 0 11` (the remnant of FondReel3) |
    | (2, 3) | `1^7 0 11` |

  The wake-up layer starts with `111 00`: the `111` is the piece placed by the collision passage
  (`W <* [1;1;1] <* [0;0]`). The wall of Phi (`1^165` on the blank tape) is a sequence of `111` pieces.
- **R** (right context): unconstrained in this version. It is made of what remains above the bottoms:
  old frozen counters (merged mark `1^7` followed by blocks: shape F22), debris of eaten pieces
  (`000`, `0 1^(3m) 0 0`, `0 1^(3m) 0 111`, `PlongeeK.debris`), remnants `1^6`, vestiges `1^6 0^6 1^.. 0 1^..`.

What version 0 **does not contain yet** (to be decided with the benches): the budget constraints (length of the
walls above a layer, number of zeros at the bottom: `Budget.v`), the exact shape of R, the link between R and the
left (a remainder on the right corresponds to a layer on the left).

## 3. The expected arrows, and their lemmas

| From a configuration of `Inv` | Arrival | Lemmas (map) |
|---|---|---|
| counter, n >= 4 | passage: same shape, wall + one piece | `FermetureK.fermeture_k`, `fermeture_pm_complete` (F18, F19, F21) |
| level ending (empty block at the head, `[1, 0]`) | dive through the pieces | `PlongeeK.plongee_murk` (F2, F3) |
| dive down to a wake-up layer | bottom: ascent counter (empty tail) on the wall under the layer | `ReveilGeneral.fond_reveil_6`, `fond_reveil_7_*`, `FondReel3`, `Fond.fond_niveau` (F4, F6) |
| ascent counter with an empty tail | junction: counter in PM, or dive | `Jonction*`, `Budget.fond_jonction_reveil_6_pm` (F5) |
| dive down to the blank tape | Phi: counter on `1^165` | `Phi.phi`, `Budget.phi_219` (F12) |
| counter, n < 4 before a remainder | collision: wake-up, absorption, birth of c = 2 | `ReveilGeneral.reveil_general` (F22), `Collision6` (F7), F8, F10 (bench) |

## 4. Questions the benches must settle

1. Do the real trajectories (passages 2 to 6) stay in `Inv` at every return seen?
2. From thousands of configurations drawn in `Inv`, does the machine always come back into `Inv`? If not,
   which exits, grouped by type?
3. Do the exits come from real configurations, or from combinations that the machine does not produce (to be excluded
   from `Inv` by a budget or shape constraint)?

## 5. Bench results (10 December 2026; files in `bb6/invariant/resultats/` (bench file, not included))

### 5.1 Real trajectories (passages 2 to 6, up to 5 x 10^61 steps)

`releve_reel.py`: every possible return seen at exact step by the hybrid simulator is classified (the returns skipped by
the accelerations are passages by the proved rules A, B, C, or cycle jumps).

- **45,400 returns in the invariant**, of which 68 ascent counters with an empty tail;
- **413 returns outside the invariant, all of the same type**: fewer than 4 zeros before an obstacle (collision in progress,
  excluded by construction), each followed by a return into the invariant;
- **no other exit**: no wall outside the grammar, no list outside PS0, no unreadable counter.
- The 5 level starts of passages 2 to 6 (lefts of 25 to 859 runs, with stacked wake-up layers) are
  in the grammar.

### 5.2 Generated configurations (real table, `pas.c` (bench file, not included) checked against `liste2.TABLE` over 100,000 steps)

Each configuration is followed from transition to transition (next configuration of the invariant) up to
10 million steps.

| Profile | Configurations | Successful transitions | Halts | Blockings | Detours (returns outside the invariant crossed) |
|---|---|---|---|---|---|
| "budget" (base wall >= 219 ones, at least 5 pieces `111` above each layer) | 900 | 14,649,296 | 0 | 0 | collisions 12,202; wall outside the grammar 211 (2 configurations); unreadable counter 2 |
| "free" (arbitrary sizes) | 300 | 5,681,250 | 0 | **5** | collisions 64,628 |

Events crossed (budget profile): 5,566 transitions with a dive, bottom or junction; 4,752 dives down to the
blank tape (Phi).

**The 5 blockings of the free profile**: the dive reaches the blank tape with too few zeros on the right; the head then
goes left on the blank tape writing `1111 00` endlessly (no return to the wall in 3 million steps). This is
exactly the hypothesis of the 220 zeros of `Phi.phi` that is missing: **the zero budget must be part of the
invariant** (the budget profile, which respects it, has no blocking).

### 5.3 What this says (honest reading)

1. **No new shape in reality**: on passages 2 to 6, every return seen is in the invariant or in
   collision.
2. **The exits to be proved are detours, of a small number of types**:
   - the collisions (fewer than 4 zeros): F7, F8, F10, F22 and their irregular cases, already known;
   - a transient wall outside the grammar (2 generated configurations out of 900; pattern `0 11 0 1^8 0 11 0 11 0 11 ...` at the
     top), to be traced;
   - a transient unreadable counter `1^7 0 1^4` (twice), to be traced;
   - the zero budget of Phi (free profile only).
3. **Limits of this bench**: version 0 is permissive (free right context, arbitrary list for the ascent with
   an empty tail); "coming back into the invariant" does not say by which lemmas; the generated configurations are small
   (large-scale budgets are only seen in the real trajectories); the generator of the right context is
   a hypothesis (old frozen counters, debris, remnants, vestiges).

## 6. Tightened version (version 2, 10 December 2026, evening)

### 6.1 What is added

- **Right context** = what a dive leaves (`FondReel.DebutPlongee`), repeated: debris of pieces
  (`000`, `0 1^(3m) 0 0`, `0 1^(3m) 0 111`), then the remainder of the dead counter: frozen list `1^(3k+1)` blocks tail
  (k >= 2, `reste_vide`), or merged tail `0 1^(3j) 0 tail` (`reste_queue`), or a junction remnant
  (`1^7`, `1111`, `1111 1^(m+1)`: `FondReel2.SortieJonction`). A vestige `1^6 0^6 1^x 0 1^y` is a debris followed
  by a merged tail; a remnant `1^6` is the debris of a piece `mur_k 2`.
- **Budget**: a wake-up layer covered by another one has above it at least 5 pieces `111`
  (the hypothesis "p >= 5" of `Budget.fond_jonction_reveil_6_pm`). The top layer is free (level in progress).
- Discarded attempt: "base wall >= 219 ones as soon as a layer exists" is **false in reality** (1,402 real returns
  outside the rule, up to 10^61 steps): real layers rest on the wall of 24 ones of Phi (first bottom of
  `FondReel3`). The threshold of 220 zeros of Phi is therefore not a fixed wall length.

### 6.2 Results

| Bench | Result |
|---|---|
| Real trajectories, passages 2 to 6 | **45,400 returns out of 45,400 in the invariant**; 413 collisions in progress (excluded by construction), all followed by a return into the invariant; **no exit** of context, budget or wall |
| Generated configurations, budget profile (600, context drawn in the grammar) | 6,970,646 transitions; **no halt**; 393 complete chains; 206 chains exited by the budget; 1 blocking; detours: collisions 5,921, context outside the grammar 337, wall outside the grammar 6,689 (a few configurations) |
| Generated configurations, free profile (200) | 2,670,193 transitions; no halt; 5 blockings (dive down to the blank tape without enough zeros, as in version 0) |

### 6.3 Honest reading

1. **On reality, version 2 is exact**: no real return leaves it.
2. **On generated configurations, it is not closed**: three families of exits, never seen in
   reality:
   - **budget**: a wake-up covers a young layer (fewer than 5 passages): the woken counter hits a
     new obstacle too early;
   - **context after a collision**: collision remains (for example `1^12 0 0 1 0 1^6 0 1^13`,
     `1^3 0^12 1^3`) that the context grammar does not describe;
   - **wall after a collision with mark k >= 2** (the traced detour: collision just after E1, mark `1^10`); a
     real collision with mark 2 was seen once (passages 2 to 6), without exit.
3. Common cause: the generator freely combines a counter, a wall and a context. In reality, the right
   context of a counter is **exactly** what its own dive left: it is **coupled** to the left (the
   layers) and to the history of the level. Version 2 does not contain this coupling. This is the next step if one
   wants a closed invariant: either describe the coupling, or prove the collision lemmas for all the contexts
   of the grammar (more lemmas, but each one simpler).

### 6.4 The two unknown detours of version 0 (traced, `bb6/invariant/tracer_detour.py` (bench file, not included))

- **Wall outside the grammar**: collision of a counter that still carries the generalized mark `1^10` (just after E1)
  with a remainder: the layer left (`0 11 0 1^8 0 11 0 11 ...`) is none of the 8 wake-up layers. In
  reality (passages 2 to 6): the collisions happen with mark 1 (384), with a lone mark `1^13` (28, empty ascent
  counters), and once with mark 2; never with mark 3. Possible in principle: a wake-up lemma with
  mark k will be needed (generalization of `reveil_general`, as `fermeture_k` was of the family) or a proof that it
  does not happen.
- **Counter `1^7 0 1^4`**: intermediate step of a collision with a remnant `1^6` (F7, c = 2): the configuration
  after it is in the invariant. Not a new shape: a step inside a collision arrow.

## 7. Version 3: coupling of the right context with the history (10 December 2026, night)

Tools: `invariant/inv3.py` (predicate `classer_v3`, history generator `Histoire`), `banc_v3.py` (bench file, not included) (closure
bench on coupled configurations), `releve_couplage.py` (bench file, not included) (real trajectories, measurement of the coupling). Results
in `bb6/invariant/resultats/v3-*` (bench file, not included). No `.v` file touched; nothing here is proved.

### 7.1 The coupling, as read on the real trajectories

The tape of a return to the wall is **the stack of dead levels, rewritten in place**.

1. **A dive rewrites in place the wall it eats**, piece by piece and without moving anything: `111` -> `000`,
   `mur_k m` -> `0 1^(3m) 0 0`, `mur_pont m` -> `0 1^(3m) 0 111` (same lengths: this is `PlongeeK.debris`, read
   as an image). The dead counter also stays in place (`reste_vide`: merged mark `1^7`, blocks, tail;
   or `reste_queue`), then come the n zeros it had in front of it, then its own context, intact.
   Checkable consequence: in the right context, **a gap between two piece debris has a length that is a multiple
   of 3** (image of the `111` pieces eaten between two E2 marks). Measured on passages 2 to 5 (15,117 returns in
   the invariant): the shapes `D6 Z0 D6 Z0 ...` (remnants `1^6` separated by gaps that are multiples of 3, image of the cascades
   `1^a 0 11 0 1^b 0 11 0 ...`) dominate; **147 returns (1%) violate the rule**, all in the c = 2 regime or
   just after a bottom, with the fixed patterns of Phi and of the junction (`1^6 0^6 1^3 0 1^6`, `1^3 0^5 1^7 0 1^6`,
   `1^6 0 0 1^6 0 1^7`): these are the remnants of the fixed computation F12, not a new mechanism.
2. **At the bottom** (dive stopped on a layer `00 rstack(L') ... SUF 11`), the ascent counter receives the list
   L' (blocks of the same length as `rstack(L')`), and its context is: the zeros coming from the suffix of the layer and from the
   new wall `11 1^(3p)` (that is the budget `3p + 2` of `Budget.v`), then the image of the non-`111` pieces of the eaten
   wall (debris, in the order of the wall), then the remainder of the dead counter, then its n zeros, then its context. The context
   of an ascent counter is therefore **entirely determined by the wall that was above the layer and by the
   counter that died on it**. Measured: at the bottom, n is a multiple of 3 in 53 cases out of 55 (the `0 1111` and the `00`
   compensate each other), the other two are bottoms of Phi.
3. **At the wake-up** (collision with a frozen list `1^7 blocks 0 tail` at the head of the context, F22): the current counter
   is frozen in a layer placed on its wall (`111 | 00 rstack(L) 1 (110)^j SUF(c, g)`), the frozen list restarts on
   the new wall `11`, and **the context of the woken counter is exactly what followed the frozen list**: the n
   zeros that the dead counter had in front of it at its death, then the context of that dead counter. Successive wake-ups
   therefore move the stack of contexts up by one notch each time: the context of a counter with m layers is the
   context left by the level that died m dives ago.
4. **Phi** (dive down to the blank tape): the image of the base wall is entirely zeros (if the wall has only
   `111` pieces) and the new wall `1^165` plus the fixed counter cover its first 186 cells (48 cells
   more to the left, then 165 + body); the rest of the image, the remainder of the dead counter and its context follow.

Real collisions (passages 2 to 5, 254 cases): all with mark 1 and offset 6, gap 1 or 2, on a remnant
(`1^6`: 128, `1^12`: 49, `1^3`: 54, `1^9`: 2); no frozen list hit at exact step (the wake-ups of passage 6
are in `v2-reel-p2-p6.json` (bench file, not included): 384 with mark 1, 1 with mark 2). The 19 readings "mark `1^13` with an empty tail"
are the intermediate step of Phi (`1^13` on the wall of 5), not collisions.

### 7.2 Definition of version 3

`Inv3` = readable counter (mark k >= 1, list PS0, tail c in {6, 7, 2} or empty tail with mark 1, n >= 4 zeros)
and wall in `GAUCHE2` (grammar of the walls with the budget of the covered layers), **and** right context in the
stratified grammar

    CONTEXTE3 ::= STRATE* 0* IMAGE 0*
    STRATE    ::= 0* IMAGE RESTE
    IMAGE     ::= (000)* ( ILOT (000)* )*          in-place image of a MurK wall
    ILOT      ::= 0 (111)+ 0 0 | 0 (111)+ 0 111    debris of a piece mur_k m or mur_pont m
    RESTE     ::= reste_vide | reste_queue | junction remnant (as in version 2)

(STRATE = stratum, ILOT = island, RESTE = remainder.) The difference with version 2: the zeros of a stratum are free **only before the image** (they are the n
zeros of the dead counter); inside the image, the gaps are multiples of 3.

The **history generator** (`inv3.Histoire`) no longer draws counter, wall and context independently: it starts
from a base wall and a counter on the blank tape, then applies events (passages: one piece per passage,
3 zeros fewer; dive: in-place image, remainder, bottom on the layer or Phi; regular wake-up (c, g); absorption
of a remnant), keeping the stack of layers, walls and contexts. "Budget" profile: base wall of 73 to 90
pieces and at least 5 passages after each wake-up (the observed budget); "free" profile: arbitrary sizes.

### 7.3 Bench results

| Bench | Result |
|---|---|
| Coupled configurations, budget profile, seeds 71 and 73 (600 configurations, 20 transitions each) | 11,629 transitions; **no halt, no blocking, no wall outside the grammar**; 573 complete chains, 27 exited by the budget; detours: collisions 900, context outside the v3 grammar 591 |
| Coupled configurations, free profile, seed 72 (150) | 2,983 transitions; no halt or blocking; 148 complete chains, 2 exited by the budget; detours: collisions 73, v3 context 159 |
| Real trajectories, passages 2 to 5 (`v3-couplage-reel-p2-p6.json` (bench file, not included); passage 6 was still running at the end of the work session, the script rewrites the file when it finishes) | 15,117 returns in the v2 invariant, 254 collisions; mod 3 coupling checked on 99% of the contexts, the 147 exceptions are the fixed remnants of Phi |

Reading by type of exit:

- **Wall outside the grammar: gone** (6,689 detours in version 2, 0 in version 3). Family (c) of version 2
  came from contexts drawn at random in front of a counter with a generalized mark.
- **Context outside the v3 grammar** (detours, never a chain exit: the next configuration is in Inv3):
  patterns `1^6 0^13 1^3 0^9 1^17 0^26 1^9 0 1^8`, `1^6 0^7 1^3 0^6 1^16 0 1^2`, `1^3 0^10 1^6 0 1^3 0^9 1^7 0 1^9 00 1^2`.
  These are contexts **during** a collision or just after an absorption of a remnant (tail being
  rewritten): the stratified grammar is too strict by one or two cells on these intermediate steps, like the
  remnants of Phi in reality. To be widened (image + fixed patterns of Phi and of absorption), not a new mechanism.
- **Budget of the walls (chain exit, 29 out of 750)**: a wake-up covers a young layer. In all the examples,
  the history contains a Phi: the fixed counter of Phi (body of 45 cells) has in front of it only the image of the base
  wall (73 to 90 pieces, minus the 186 covered cells) before the remainder of the dead counter, it hits it in a few
  passages, and the woken counter hits in its turn. **The coupling is not enough to close the budget**: what is missing is
  the dynamic property "a woken list makes at least 5 passages before the next collision", which in
  reality holds by scale (the base wall of a real Phi is 4^k cells, not 219). Candidate formulation for
  Inv3: the room between two consecutive remainders of the context (and between the counter and the first remainder) is at least
  5 passages (17 cells plus the growth of the body), or else the first obstacle is a debris.

### 7.4 Collisions with a generalized mark k >= 2 (question 4)

- In the coupled benches, most of the "marks k >= 2" counted in collision are "empty tail" readings
  of an ordinary counter (`1^7 blocks` read as a merged mark): ambiguous readings, not collisions with mark k.
- **Real collisions with mark k >= 2 (with a tail) seen**: `k = 4, c = 7, g = 1, remnant 1^12` (twice, seed 71),
  `k = 4, c = 7, g = 1, remnant 1^6` (seed 73), `k = 3, c = 6, g = 1, remnant 1^9` (seed 71), `k = 2, c = 6,
  g = 1, island 1^11` (seed 72). All on a **remnant**, never on a frozen list; all the chains
  concerned came back into Inv3 without a wall outside the grammar. In reality: a single collision with mark 2 in
  45,400 returns, never with mark 3.
- Answer (ii), argument by coupling: the mark `1^(3k+1)`, k >= 2, is born from a merge `1 0` at the head (E1, F19)
  and lasts only **one passage** (F21: `fermeture_k` gives back mark 1 on `mur_k (k-1)`). A collision with mark k
  therefore requires the obstacle to be at fewer than 4 zeros at the return immediately following E1. In a coupled
  configuration, the first obstacle of a level counter is a piece debris (image of the dead wall): the collision with
  mark k on a **remnant** is possible (seen on the bench, without exit); a frozen list is reached only after
  the complete image of the dead wall, hence after at least as many passages as that wall had pieces, and the mark has
  become 1 again long before. The wake-up with mark k (layer `0 11 0 1^8 0 11 ...` of version 0) therefore does not happen in
  a coupled configuration; it still has to be proved that "collision with mark k on a remnant gives back Inv3" (bench: yes).
  This is not a proof: it is a coupling argument with the elements of the bench.

### 7.5 Does the invariant close?

On the real trajectories, yes (version 2 exact, mod 3 coupling checked at 99%, exceptions = Phi). On the
coupled configurations: **no halt, no blocking, no wall outside the grammar**; two exits remain:
the context grammar too strict on the intermediate collision steps (to be widened, mechanical) and **the
budget after Phi**, which requires a dynamic property on the woken lists that neither version 2 nor the
coupling alone express. Stopping rule: **not triggered** (no new mechanism; everything that was seen is
described in the map: F7, F12, F21, F22).

### 7.6 Independent check (11 December 2026)

- Real trajectories, passage 6 included (`releve_couplage.py`): **45,400 returns in the invariant**, 413 collisions
  in progress.
- Same bench, new seeds, **chains of 5,000 transitions** instead of 20 (seeds 81 to 84, 600 configurations,
  2,633,132 transitions, files `v3-controle-long-*.json` (bench file, not included)):
  - **no halt, no blocking**;
  - 75 chains out of 600 (12.5%) exit by the budget of the walls (a wake-up covers a young layer);
  - v3 context detours: 1,805 (collision remains, grammar too strict by a few cells);
  - **3,337 "wall outside the grammar" detours in one configuration** (seed 82, no. 65, after "dive, Phi,
    passages 7"): a layer `... 0 11 0 11 0 1^11 0 11 0 11 0 11 ...`, of the same family as the layer of the
    collisions with a generalized mark of version 0;
  - collisions with mark k >= 2 **on a frozen list**: about 100 at k = 2, 28 at k = 4, 5 at k = 3 (bench readings).
- **Correction of conclusion 4**: the argument "a collision with mark k >= 2 never reaches a frozen list in
  a coupled configuration" is not confirmed by the long chains. It remains to settle whether these readings are
  real collisions with mark k (or ambiguous "empty tail" readings) and to describe the layer of seed 82.

### 7.7 The collisions "with mark k >= 2 on a frozen list", followed cell by cell (11 December 2026)

Tool: `bb6/invariant/suivre_marques.py` (bench file, not included) (same seeds 81 to 84, chains of 5,000 transitions; results
`v3-marques-*.json` (bench file, not included)). For each return read this way, it is compared with the last return in the invariant (position of the
head, mark and list of the counter at that time) and the surroundings of the head are examined.

- **127 cases out of 132 are ambiguous readings, not collisions**: the reading retained is "empty tail"
  (c = None) before `1^7 0^n` or `1^13 0^n`, with n often large (up to 14,248 zeros). `1^7 0^n` is the intermediate
  step of the junction for the list [1] (`FondReel2.jonction_1_debut`: `1 0 0 1^7 0^(n-6)`); `1^13 0^n`
  is an intermediate step of Phi. The bench counted them as collisions by a classification error.
- **5 cases out of 132 are real collisions with mark 3** (`1^10`, just after E1), with a tail (c = 6 or 7), at 1 or
  2 zeros from a frozen list (`1^7` or `1^10`). None with mark 2 or 4 and more. In reality (passages 2 to 6):
  none with mark 3.
- **The layer outside the grammar of seed 82 (no. 65) does not come from a mark k >= 2**: it is a collision with
  mark 1, c = 7, at 2 zeros from a frozen list `1^7`, that is the **known irregular case of F22** (c = 7 and even
  gap: absorption then wake-up). The layer it leaves (`0 11 0 11 0 1^11 0 11 0 11 0 11 0 111`) is not among
  the 8 regular layers: it must be added to the grammar with the lemma of the irregular cases.

### 7.8 Mechanical widening of the right context (11 December 2026)

- Rule added (`inv3.CONTEXTE3B`, used by default): outside the remainders of dead counters, every run of ones has
  a length that is a multiple of 3 and is separated by at least one zero (image of an eaten wall, possibly retouched by
  a collision); the remainders keep their exact shape. It accepts the 48 context detours recorded.
- Bench corrected: a lone mark before zeros (`1^7 0^n`, `1^13 0^n`) is classified as "intermediate step
  (junction or Phi)", no longer as a collision.
- Results (seeds 81 to 84, chains of 5,000 transitions, 600 configurations, 2,643,287 transitions): **no
  halt, no blocking**; context detours: **5** (instead of 1,805); 73 chains exited by the budget;
  3,337 wall detours in a single configuration (irregular case c = 7, even gap, section 7.7).
- Real trajectories (passages 2 to 6, `releve_reel_v3.py` (bench file, not included)): **45,400 returns out of 45,400** in the widened invariant.

### 7.9 Missing wake-ups (11 December 2026; independently checked)

- **Proved in Rocq** (`ReveilIrregulier.v`, 38 statements, without `Admitted`; independent recompilation: 381 "Closed under
  the global context" out of 381): **`reveil_k_m`**, the wake-up for a counter with an arbitrary mark k and a frozen
  list with an arbitrary merged mark `1^(3m+1)`, for the 8 regular cases (c, g), every counter list (relation
  `coll`), every frozen list having a passage; corollaries `reveil_k`, `reveil_m`, `reveil_1111`,
  `reveil_general_retrouve` (the old statement is the case k = 1, m = 2).
- **Law D_m** (bench `bb6/collision/reveils/` (bench file, not included), 150 cases per family): against a merged mark `1^(3m+1)`, the layer
  is the regular layer whose last `110` before the final `11` is repeated m - 1 times. Added to the grammar of the
  walls (`inv.REV`). A wake-up with mark k leaves the piece `mur_k (k - 1)` then the ordinary layer: already in
  the grammar.
- **Irregular cases** (bench): c = 7 even gap and c = 2 gap 1 = absorption (1 to 4 returns, like F7) then a regular
  wake-up against the remaining list, with mark `1111` most often (law D_1). Not proved end to end: the absorption
  phase (F7 for c = 7 and c = 2) remains on the bench.
- **Correction (independent check)**: it had been claimed that the layer outside the grammar of seed 82 is a D_1 layer.
  This is not confirmed: the complete left at the time of the detour is `1^192 0 11 0 11 0 1^11 0 11 0 11 0 11 0 111`,
  **without any `0 0`**, so it is not a wake-up layer; the bench still rejects it with the law D_m (3,337
  detours, one configuration). The head is then before `1^7 0 1^9 0 0 1^6 ...`: a step of the irregular case
  c = 7, even gap, to be described.

### 7.10 The budget (11 December 2026; independently checked)

- Established fact (overnight bench, `bb6/invariant/resultats/banc-budget.md` (bench file, not included)): in reality, p < 5 is frequent
  (122 wake-ups out of 226); these levels die by a level ending (`[0]`, `[1; 0]`, `[2; 0; 1; 1]` after a
  passage), never covered by another layer.
- **Proved** (`BudgetPetit.v`, 21 statements; independent recompilation: 397 "Closed" out of 397, no `Admitted`): the exact
  bottom under a new wall without a marked piece; death by `[0]`: the bottom is **literally a PM return**, without
  junction; death by an empty block with p >= 1: first junction step served before a frozen list; death by
  `[1; 0]`: 3p + 6 zeros before the vestige `1^6 0 1^7` (F8). For c = 6.
- **Proposed budget rule** (instead of "at least 5 pieces `111` above every covered layer"):
  a layer needs p >= 5 only if it is **covered by a collision**; a layer consumed by the
  dive of its own counter (death by a level ending) has no condition. To be coded in the grammar and the
  generator (inv3.Histoire), then to be rerun on the bench.
- **Still open**: F8 (vestige) is now on the critical path (62 real wake-ups); the wake-up that follows the
  served junction (gap 4 or 5); `[0]` with p >= 1; c = 7 and c = 2 layers; c = 6 gap 2 or 3 with tail 0.

### 7.11 F8, the collision with a vestige (11 December 2026; independently checked)

- **Proved** (`VestigeF8.v`, 34 statements; independent recompilation: 431 "Closed" out of 431, no `Admitted`): the vestige
  `1^(3a) 0 1^c'` is reread as digits (tape equalities for a gap <= 3; exact rule A then rereading
  for 4 to 7 zeros), the lists obtained are in the family, and the link with the death of a wake-up by `[1, 0]` for
  the three offsets is made (`reveil_p_10_vestige`). F8 is no longer a "bench only" case.
- **Correction**: the law at 4 zeros is `L ++ [j; a + 2]`, not `L ++ [j; a]` (reading error in
  `f8-resume.md` (bench file, not included), corrected; spotted on the raw data, confirmed by the proof).
- **Remaining**: n = 7 with j = 0 and a list ending with 1 (never seen on the bench); the end-to-end chaining
  (ascent list without an empty block, cases on k').
