# How many 5,730-point kissing configurations in R^17 does Cohn–Li's layered construction give?

> Paths inside the scripts are those of the machine they ran on (`/home/claude/...`); point them at this folder and at `../py/config.json` and `../rebuilt/py/config.json` to rerun.

**Answer: exactly 2 up to isometry, within this construction** (CORE fixed, 384 deep-hole vectors chosen).
Cohn–Li's published file is in one class and the rebuilt file is in the other.

All numbers come from the scripts in this directory (Python 3.13, numpy, scipy/HiGHS; one core, run with `-I`).
Run them in order `s1` … `s9`. `s2_structure.py` and `s3_lp.py` were exploratory: s3's unsymmetrised average
certificate did **not** survive rational rounding (257 violations), and nothing below relies on it.
`s5_lp_sym.py` replaces it.

## Data checks (s1)
- Both files have 5,730 distinct rows, all with norm 72, and max off-diagonal inner product 36.
- They share 5,410 rows. The symmetric difference is 640 rows (320 on each side), all in the ±2 block.
  The CORE (5,346 rows: 2 poles, 480 of shape (±6,±6), 3,840 octad rows, and 2×512 hexad rows at ±3) is identical in the two files.

## 1. Admissible patterns
- 1,024 patterns are admissible at h=+2 and 1,024 at h=−2. The **two sets are identical**, and the set is a
  **linear code K** (it contains the all-+ pattern and is closed under XOR), with dimension 10.
- K's weight distribution is {0:1, 4:60, 6:256, 8:390, 10:256, 12:60, 16:1}.

## 2. Block constraints
- Two block vectors at the same height have inner product 72−8d. At opposite heights it is 56−8d, where d is the Hamming distance (checked on 40,000 random pairs).
  So same height needs d≥5 and opposite heights need d≥3.
- Inside K every nonzero distance is even and ≥4, so:
  - at the same height the condition is "distance ≠ 4": P and N are independent sets in Cay(K, W4), where |W4|=60.
  - across heights the condition is "P ∩ N = ∅".

## 3. Enumeration
- **α = 192, proved with an exact certificate (s5).** The Delsarte/θ' LP was symmetrised under the 11,520 coordinate
  permutations in G. This gives 10 orbits on K and 10 on characters. The certificate is
  b ≥ 0 on characters, g = Σ b_y χ_y, with g(0)=191 and g(x) ≤ −1 off W4∪{0}.
  - It is the average of 10 vertices of the optimal face, each solved exactly in rationals.
  - It was checked in integer arithmetic on the full 1024×1024 character table.
  - b_y>0 on 1,002 characters and is 0 on a set T of 22 characters.
- **Completeness (proved).** Take any independent C with |C|=192. Then
  0 ≤ Σ_y b_y|Ĉ(y)|² = Σ_{c,c'} g(c−c') ≤ 192·191 − 192·191 = 0.
  So Ĉ(y)=0 for every y ∉ T, and 1_C lies in span{χ_y : y∈T}.
  - The annihilator of T is a subgroup **H0 of order 32 with weights {0:1, 8:30, 16:1}** (a copy of RM(1,4), i.e. Cohn–Li's C5).
  - Every χ_y with y∈T is constant on H0-cosets. **So every maximum independent set is a union of exactly 6 cosets of this single H0.**
  - This confirms Cohn–Li's Lemma 3.1 form, and shows the subgroup is the same one for every maximum independent set.
- The quotient Cay(K/H0, ·) has 32 vertices and degree 15. Each "bad" coset contains 4 words of weight 4.
  - Exhaustive search over the C(32,6) subsets finds **32 independent 6-sets**. These are the 32 translates of one set.
  - There are no independent 7-sets.
  - All 32 were re-checked as 192-point independent sets on the 1,024-vertex graph.
  - **Maximum independent sets per height: 32.**
- **Valid (P,N) pairs: 512** (ordered: P at +2, N at −2, disjoint).
  - Cohn–Li's pair, cosets ((0,7,9,19,21,24),(3,5,8,16,23,25)), is among them.
  - The rebuilt pair, cosets ((0,6,11,19,20,26),(1,7,10,18,21,27)), is among them.

## 4. Isometry classes
- **G (s4).** G is the group of signed permutations preserving CORE.
  - A signed permutation is an isometry of the form Σ_{i<16} x_i y_i + 2x_16y_16 only if it sends coordinate 16 to itself, because that is the only coordinate with weight 2. So coordinate 16 only gets a sign e.
  - The permutation part must preserve the 30 octad supports and the 16 hexad supports. Backtracking finds 11,520 such permutations.
  - For each (π, e), the admissible signs are given by parity constraints. These are exact, because every support class is a full parity class. Random samples and all signs for 100 (π,e) pairs were verified on the whole CORE.
  - Each (π, e) admits a coset of K. So **|G| = 11,520 × 2 × 1,024 = 23,592,960**.
  - G contains −I, which is the antipodal map and swaps heights.
- **Upper bound (s7).** G acts on the pairs by (P,N) ↦ (πP⊕s, πN⊕s), swapped when e=−1. There are 46,080 distinct actions on the coset data.
  - **2 orbits**: sizes 480 and 32.
  - Orbit-stabiliser was checked: 480·49,152 = 32·737,280 = |G|.
- **Lower bound (s8).** The two orbits already have different multisets of pairwise inner products, so they are not isometric.
  The multisets of per-vector histograms also differ (6 versus 5 distinct histogram types).
- 2 orbits and 2 invariant classes, so the count is **exact: 2**.

## 5. Classes
In the table below, counts are of unordered pairs and only the values that differ between the classes are shown.
The classes share −72:2673, −56:192, ±36:942720, ±18:3440640, ±12:804864 and 0:5868000.

| class | orbit size | stabiliser in G | −40 | −24 | −8 | 8 | 24 | contains |
|---|---|---|---|---|---|---|---|---|
| A | 32 | 737,280 | 3,840 | 49,536 | 38,400 | 8,832 | 65,664 | **Cohn–Li file** |
| B | 480 | 49,152 | 2,816 | 53,632 | 32,256 | 12,928 | 64,640 | **rebuilt file** |

The invariants computed from the files themselves match their classes (hashes are in `results.json`).

## Proved vs assumed
- **Proved computationally:**
  - Everything above, within the stated construction: CORE fixed as in the files, and block vectors of the form (±2^16; ±2) with 384 of them.
  - The completeness of the max-independent-set enumeration rests on the exact LP certificate, not on any assumed coset structure.
- **Not addressed:**
  - Isometries other than signed permutations. These are not needed, because the lower bound uses Gram invariants.
  - Configurations outside this construction, e.g. a different core or other block shapes.
  - The stabilisers are within G. The full isometry groups of the two configurations could be larger; this does not affect the count.

## Files
- Scripts: `s1_admissible.py`, `s4_group.py` with `perms.py`, `s5_lp_sym.py`, `s6_enumerate.py`, `s7_orbits.py`, `s8_invariants.py`, `s9_collect.py`
- Exploratory: `s2_structure.py`, `s3_lp.py`
- Results: `results.json`
- Intermediate data: `data_core_adm.json`, `G.json`, `lp_sym.json`, `enum.json`, `orbits.json`, `invariants.json`
