# gen_kissing.py: kissing-configuration coordinates -> runner-sized Lean 4 certificate files

Generalises `gen_kn12.py` (Long Table, item 12-lower, 841 points in R^12). Exploration only: nothing here was
posted or pushed; `/home/claude/congress-lean` was only read.

Files: `gen_kissing.py` (the tool), `kissing_main_template.lean` (the parametric main file; must sit next to the
script), `meas.py` (build + time + peak RSS under the shared lock), `tests/` (inputs, logs).

## What it proves

For N vectors in R^d read from the input file, the main file (`<prefix>.lean`) proves

```lean
theorem tau<d>_ge_<N> :
  ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C.card = N ∧ (∀ x ∈ C, x ≠ 0) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Real.pi / 3 ≤ InnerProductGeometry.angle x y
```

and `file_vectors`, tying every vector of `C<N>` to a row record `u` with coordinate j = (p_j - m_j) / 10^k.
The design is exactly the D12 one: exact rationals -> per-row 10^k scaling (integers) -> each vector as Nat
positive/negative parts -> pair test `P <= M` or `4 (P - M)^2 <= n1 n2` in Nat -> `decide +kernel` per block of
consecutive rows against all later rows -> combiners -> Mathlib main file.

## Usage

```
python3 -I gen_kissing.py INPUT OUTDIR --dim D --prefix KN12 [--pairs-per-block 23500] [options]
```

* INPUT: one vector per line, D numbers (whitespace or commas), decimals or integers, exponent forms allowed
  (`7.17e-05`); blank lines and `#` lines skipped. Fractions like `1/3` are rejected (rows must be decimal: the
  statement ties the vectors to the file through 10^k).
* `--prefix P`: module prefix and Lean namespace; files are `P_V`, `P_D00..`, `P_Vecs`, `P_B00..`, `P_C0..`, `P`.
* `--pairs-per-block` is the MEAN pairs per block (number of blocks = round(total pairs / target), blocks balanced by
  pair count, at least one row each). 23,500 on d=12 with 20-digit rows gave 3 GB per block; see "Memory" below, the
  right target depends on d and on digit length.
* `--fanout F` (default 10, max 10): max imports of a combiner or data-join file. `--data-limit` (default 23,000)
  max characters of a data file. `--import-root` (default `LongTable`). `--item`, `--source`, `--source-note`,
  `--sha256`, `--gen-name`, `--n`: header text and assertions (see `--help`).
* Output also has `blocks.json` (same keys as the D12 one) and `manifest.json` (counts, file sizes, imports).

## What is parametric

* Record: `d` positive fields `p0..` + `d` negative fields `m0..` + `k`; `dotP`, `dotM`, `cz`, `Fin d`, theorem names.
* Data files: split automatically: the least number of equal-row-count files whose largest rendered file is under
  `--data-limit` characters. If that exceeds `--fanout` files, a data-join tree is added (`P_E<i>` modules defining
  `e<i> := d.. ++ d..` with a length lemma; deeper levels `P_E<L>_<i>`), so `P_Vecs` never has more than 10 imports.
  A data file with more than 100 rows uses `decide +kernel` for its length lemma (plain `decide` hits the max recursion
  depth at 306 rows; found in the d=9 test). Up to 100 rows the text is the D12 text.
* Combiner TREE: level 1 groups the blocks (at most `--fanout` per file, split as evenly as possible; `P_C<i>`),
  level L>=2 groups the combiners (`P_C<L>_<i>`), until at most 9 nodes remain (the main file imports Mathlib + those, so
  at most 10). Each combiner proves the segment statement by a right fold of `all_take_add` (`all_drop_add` for the segment
  that runs to the last row). The main file folds the top nodes the same way.
* Width of the numbering grows with the count (`B00` .. `B99`, `B000` ..).
* Main template: `kissing_main_template.lean`, placeholders `@D@ @N@ @NS@ @ITEM@ @SRC@ @NOTE@ @GEN@ @KERNELTEXT@ @TOOLCHAIN@
  @CZ@ @ROWSALL@ @COMBIMPORTS@`.

## Checks the generator makes (all asserts; any failure stops before files are written)

* every entry: `Fraction(int, 10^k) == Fraction(token)` exactly; rows non-zero;
* the pair condition in Python: for N < 300 (or `--exact-check`) every pair in Python integers; otherwise a numpy float
  prefilter drops pairs with cosine below 0.5 - 1e-7 and EVERY other pair (all contact pairs, all failures) is tested in
  Python integers. This is a cross-check only; the proof is the kernel check;
* every file: <= 24,000 characters, <= 10 imports (Mathlib counts), declares a theorem, no `native_decide`, no run of
  160 letters/digits.

## Q(sqrt 2)

NOT generated. `--field sqrt2` accepts tokens `a+b*sqrt2` (also `a`, `b*sqrt2`, `sqrt2`, `-sqrt2`; no spaces inside a
token; a, b decimals), scales each row by 10^k so that both parts are integers, and runs the pair test exactly in
Python in Z[sqrt 2] (norm and dot product `A + B sqrt 2`, sign of `A + B sqrt 2` by `A^2` vs `2 B^2`), then exits with
status 2 and a message. What is missing is the Lean side: a record with 4d Nat fields (p, m parts of both the rational and
the sqrt 2 coordinate), `A = p.p' + 2 q.q'`, `B = p.q' + q.p'`, a Nat/Int test for `4 (A + B sqrt2)^2 <= n1 n2` (a sign test in
Z[sqrt 2], like `ok18` in KN11.lean but with a non-constant right side), and the real-analysis lemma tying it to the angle.
For configurations with a fixed norm (as KN11) the simpler `ok18`-style test applies; the general test is a larger job.

## Tests (1 Dec 2026, 2-core shared machine, Lean 4.35.0 / Mathlib 56a0058, one build at a time under flock)

Peak = max resident memory of the `lake env lean` process tree (`meas.py`, RUSAGE_CHILDREN); the ~790-800 MB floor is
the lake/lean start-up itself.

1. 841 in R^12: `gen_kissing.py` reproduces all 30 Lean files and `blocks.json` of the D12 folder BYTE-IDENTICALLY
   (run with `--gen-name gen_kn12.py --source ... --source-note ...` so the header text matches; `--gen-name` is the only
   thing that differs by default). Built here: KN12_V 1.2 s, D00..D09 1.2-1.6 s each, Vecs 2.0 s, B00 21.3 s / 2,957 MB.
2. 306 in R^9 (`tests/make_d9.py` from the KN9.lean definitions, `tests/d9_306.txt`), `--pairs-per-block 5000`:

| File | Time | Peak |
| --- | ---: | ---: |
| KN9_V | 2.3 s | 802 MB |
| KN9_D00 (306 rows, 13,077 chars) | 2.6 s | 802 MB |
| KN9_Vecs | 2.1 s | 802 MB |
| KN9_B00 .. B08 (9 blocks, ~5,200 pairs each) | 5.9-7.4 s | 851-903 MB |
| KN9_C0 | 1.8 s | 802 MB |
| KN9 (main) | 19.8 s | 4,981 MB |

   All 14 files build, standard axioms only (blocks, Vecs: none; part0: propext, Quot.sound; main: propext,
   Classical.choice, Quot.sound). Tree test: same input with `--fanout 3 --data-limit 2500 --pairs-per-block 1450`
   gives 60 files (7 data, 3 data-join, 32 blocks, 11 + 4 combiners in 2 levels, main); ALL 60 build (`tests/build_tree_d9.log`).
3. Bad pair: `tests/run_bad.sh`, output `tests/bad_pair.log`. A 2D pair with cosine just above 1/2, a row 4e-11 above a
   contact (through the numpy path, N = 307), a duplicate row, a zero row, a non-decimal and a wrong-width row are all
   rejected before any file is written (exit status 1).

Memory/time per block, measured on three configurations (block files only; all `decide +kernel`):

| Configuration | pairs/block | time | peak |
| --- | ---: | ---: | ---: |
| d=9, N=306 | 4,900 / 11,700 / 23,300 | 6-7 s / 7.4 s / 15.6 s | ~870 / ~1,375 / ~2,240 MB |
| d=12, N=841 | 5,000 / 11,800 / 23,500 | 5.4 s / 11 s / 21-25 s | ~1,010 / ~1,760 / ~2,960 MB |
| d=24, N=1,314 (synthetic) | 12,000 | 22-24 s | ~2,900 MB |

Fit: peak ~ 0.5 GB + 0.0085 MB x d x pairs, time ~ 0.075 ms x d x pairs (+1 s). Linear in pairs and d; no visible
dependence on N between 306 and 1,314. (N in the thousands is not measured.) The main file costs 5.0-5.3 GB whatever the
size (d=9: 4,981 MB; d=24, 150 rows: 5,298 MB, 28 s), so the runner's 6 GB is tight for the main file, not for blocks.

## Limits

* Q(sqrt 2) Lean side: see above.
* Blocks are whole rows against all later rows, so for N > ~23,500 the first rows alone have more pairs than the target
  (row i has N-1-i later rows; at N = 31,560 the first block is one row with 31,559 pairs, about 34% over). A finer split
  (row range x column range) is not implemented.
* Decimal input only (row scale is a power of ten, as the "tie to the file" statement needs).
* The generator and the Lean files do not know about symmetry: every pair is checked (no use of the automorphism group).
* The Python cross-check for N in the tens of thousands needs numpy; without it, it is quadratic pure Python.
* `--source-note`, `--item`, header wording are for the Long Table; the files say "Kissing numbers table, Long Table".
