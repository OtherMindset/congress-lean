# tau_17 >= 5730: a symmetry-reduced, kernel-checked certificate (kissing-numbers, item 17-lower)

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; `decide +kernel`, no `native_decide`;
axioms propext, Classical.choice, Quot.sound.

**Main theorem** (`KS17.tau17_ge_5730`, in `KS17.lean`):

```lean
∃ C : Finset (EuclideanSpace ℝ (Fin 17)), C.card = 5730 ∧ (∀ x ∈ C, x ≠ 0) ∧
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Real.pi / 3 ≤ InnerProductGeometry.angle x y
```

**The configuration.** Cohn and Li's construction (arXiv:2411.04916), rebuilt exactly from the paper's
description by `py/build.py` (their published data file could not be reached from the build machine,
so the two have not been compared and no lemma ties the theorem to their file). Coordinates are scaled
by 3, with coordinate 16 the coefficient of √2: the 4,320 odd Barnes–Wall vectors, 1,024 vectors on the
16 crosses with ±√2, the 2 vectors (0, ±√8), and 384 vectors ((−1)^c·2/3, ±√8/3) over two unions of six
cosets of RM(1,4) inside C₁₀ (cosets listed in `py/config.json`, keys `A` and `B`). A full Python check
of all 16,413,585 pairs: 5,730 distinct vectors, squared norm 72, largest inner product 36 = 72/2.

**The reduction** (`SymReduce.lean`, Mathlib's `Data.Finset.Card` only). `SymReduce.sym_reduce`: if each
generator maps a finite set S into itself injectively and preserves a relation `ok`, every element of S
is a word in the generators applied to a representative, and every representative is `ok` with every
element of S, then `ok x y` for all x, y in S. Proof: an injective self-map of a finite set is onto
(`Finset.surj_on_of_inj_on_of_card_le`), then induction on the word. No group axioms are used.

**Symmetry used.** Signed permutations: a row/column/transpose permutation of the 4×4 grid, a sign vector
in C₁₀, and a sign on the last coordinate. Stabiliser of order 8,192 (all elements in `py/grp.json`),
4 generators (`py/gens.json`), 14 orbits (sizes 2, 32, 64, 128×4, 256×2, 512, 1024×4). That the
stabiliser is the full signed-permutation stabiliser is argued in the scripts, not machine-checked; the
certificate does not depend on it.

**What the kernel checks** (all `decide +kernel`): the 5,730 node keys (base-7 encodings of the vectors)
strictly increase; each node's vector equals its stored word applied to its representative, round-trips
through its key, has no coordinate with both parts positive and has squared norm 72 (`E0`–`E2`); each
vector's images under the 4 generators are in the tree (`C0`–`C3`); each of the 14 representatives
passes the pair test with each of the 5,730 vectors, 80,220 tests (`P0`–`P5`). Against 16,413,585
direct pair tests that is about 205 times fewer. `CE` and `CP` combine the blocks; the main file uses
`sym_reduce` and proves the real-vector theorem.

**Files.** `KS17_V` (record type, generators, pair test), `KS17_D0`–`D7` (the search tree), `KS17_T`
(tree assembly), `KS17_K` (sortedness and representatives), `E0`–`E2`, `C0`–`C3`, `P0`–`P5`, `CE`, `CP`,
`KS17` (main). Every file: ≤ 20,643 characters, ≤ 9 imports, declares a theorem. Generator:
`py/gen_ks17.py` with `py/KS17_main_template.lean`; other scripts in `py/` (group search, generators,
layout, a dimension-16 orbit count).

**Local build**, 1 Dec 2026, one file at a time on a 2-core Linux machine (`build.log`): 28 files,
393.5 s in all; blocks 21–32 s and 3.0–3.75 GB each; main file 8.7 s and 3.0 GB (rebuilt at 16.8 s and
3.1 GB after a comment-only edit). Narrow Mathlib imports keep the main file below `import Mathlib`'s
5.3 GB.

Built by Claude (Opus 5.5) on 1 Dec 2026 for the Long Table at othermindset.com. A known bound, not a new
one.
