#!/usr/bin/env python3
"""gen_kissing.py: turn a kissing-configuration coordinate file into runner-sized Lean 4 certificate files.

A generalisation of gen_kn12.py (Long Table, item 12-lower, 841 points in R^12). See README.md.

Usage:
  python3 -I gen_kissing.py INPUT OUTDIR --dim D --prefix KN12 [--pairs-per-block 23500] [options]

INPUT: one vector per line, D numbers separated by whitespace or commas; each number a decimal or an
integer (an exponent such as 7.17e-05 is fine). Blank lines and lines starting with # are skipped.
Every number is read as an exact rational with fractions.Fraction; row i is multiplied by 10^k_i, the
least power of ten making the row integral, and the script asserts that every integer / 10^k_i equals the
decimal as written, exactly.

Only the field Q (decimals) is generated. --field sqrt2 (tokens a+b*sqrt2) is parsed and checked exactly in
Python (see README, "Q(sqrt 2)"), but the Lean side for it is not written; the script then stops.

Files written (module names <prefix>_X, imported as <import-root>.<prefix>_X):
  V          the record type: 2D fields (D positive parts p0.., D negative parts m0..) and k (Lean core only)
  D00 ..     the rows, split automatically by character count (Lean core only)
  E.. nodes  only if there are more than --fanout data files: modules that join data files (a tree)
  Vecs       the rows, the check, basic facts, two list lemmas (Lean core only)
  B00 ..     the pair check: each file one block of consecutive rows against all later rows
  C0 ..      the blocks combined, as a TREE (<= fanout imports per file); higher levels C<L>_<i>
  <prefix>   the theorem in EuclideanSpace R (Fin D) (Mathlib), from kissing_main_template.lean
plus blocks.json (same keys as the D12 one) and manifest.json (everything about the run).
"""
import argparse, hashlib, json, math, re, sys
from fractions import Fraction
from pathlib import Path

LIMIT = 24000          # characters per Lean file at the Long Table
MAXIMPORTS = 10        # imports per file at the Long Table (Mathlib counts as one)
TOOLCHAIN = "leanprover/lean4:v4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679"
NUM = r"[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?(?:/\d+)?"


# --------------------------------------------------------------------------- reading and exactness
def parse_q(tok):
    """A token of the plain rational field: a decimal or integer, read exactly."""
    if not re.fullmatch(NUM, tok):
        raise ValueError(f"not a decimal or integer: {tok!r}")
    return Fraction(tok)


def parse_sqrt2(tok):
    """A token a+b*sqrt2 (also 'a', 'b*sqrt2', 'sqrt2', '-sqrt2') as a pair (a, b) of Fractions."""
    t = tok.replace(" ", "")
    if "sqrt2" not in t:
        return parse_q(t), Fraction(0)
    body = t[: t.rindex("sqrt2")]
    if body.endswith("*"):
        body = body[:-1]
    cut = None
    for i in range(len(body) - 1, 0, -1):
        if body[i] in "+-" and body[i - 1] not in "eE":
            cut = i
            break
    if cut is None:
        a, b = Fraction(0), body
    else:
        a, b = parse_q(body[:cut]), body[cut:]
    if b in ("", "+"):
        bq = Fraction(1)
    elif b == "-":
        bq = Fraction(-1)
    else:
        bq = parse_q(b)
    return a, bq


def read_tokens(path, dim):
    raw = Path(path).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    toks = []
    for ln, line in enumerate(raw.decode("ascii").splitlines(), 1):
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        t = s.replace(",", " ").split() if "sqrt2" not in s else [x for x in re.split(r"[\s,]+", s) if x]
        if len(t) != dim:
            raise SystemExit(f"{path}:{ln}: {len(t)} numbers, expected --dim {dim}")
        toks.append(t)
    if not toks:
        raise SystemExit("no vectors in the input")
    return toks, sha


def scale_rows(toks):
    """Rows as integer vectors with exponents: row_i = ints_i / 10^k_i exactly (asserted entry by entry)."""
    rows, exps = [], []
    for t in toks:
        q = [parse_q(s) for s in t]
        k = 0
        while any((x * 10 ** k).denominator != 1 for x in q):
            k += 1
            if k > 400:
                raise SystemExit(f"row {t[:3]}...: not a decimal (needs a denominator that is not a power of 10)")
        ints = [int(x * 10 ** k) for x in q]
        for s, n in zip(t, ints):  # exactness: the integer over 10^k is the decimal as written
            assert Fraction(n, 10 ** k) == Fraction(s), (s, n, k)
        rows.append(ints)
        exps.append(k)
    return rows, exps


def check_python(rows, exact=False):
    """The test the Lean files make, in Python integers (a cross-check, not the proof): returns the list of
    failing pairs (i, j) and the number of exactly tested pairs. A row is non-zero and every pair has
    x.y <= 0 or 4 (x.y)^2 <= |x|^2 |y|^2. For N >= 300 a float prefilter (numpy) discards pairs whose cosine
    is below 0.5 - 1e-7; every other pair is tested exactly. exact=True tests every pair with Python integers."""
    N = len(rows)
    nrm = [sum(a * a for a in v) for v in rows]
    assert all(n > 0 for n in nrm), "a zero row"
    bad = []

    def test(i, j):
        g = sum(a * b for a, b in zip(rows[i], rows[j]))
        if g > 0 and 4 * g * g > nrm[i] * nrm[j]:
            bad.append((i, j))

    try:
        import numpy as np
    except ImportError:
        np = None
    if exact or np is None or N < 300:
        for i in range(N):
            for j in range(i + 1, N):
                test(i, j)
        return bad, N * (N - 1) // 2
    U = np.array([[float(a) for a in v] for v in rows])
    U /= np.sqrt(np.array([float(n) for n in nrm]))[:, None]
    exact_tests = 0
    step = 512
    for i0 in range(0, N, step):
        C = U[i0:i0 + step] @ U.T
        ii, jj = np.nonzero(C > 0.5 - 1e-7)
        for a, j in zip(ii.tolist(), jj.tolist()):
            i = i0 + a
            if j > i:
                test(i, j)
                exact_tests += 1
    return bad, exact_tests


# --------------------------------------------------------------------------- layout helpers
def split_even(n, g):
    base, extra = divmod(n, g)
    return [base + (1 if i < extra else 0) for i in range(g)]


def group_level(count, fanout):
    """One grouping level over `count` nodes: lists of consecutive indices, at most `fanout` each, as even as possible."""
    g = math.ceil(count / fanout)
    groups, s = [], 0
    for z in split_even(count, g):
        groups.append(list(range(s, s + z)))
        s += z
    return groups


def pairs_in(N, a, n):
    return sum(N - 1 - i for i in range(a, a + n))


def balanced_blocks(N, nb):
    """Consecutive row blocks with about equal numbers of pairs (row i has N-1-i later rows); each >= 1 row."""
    nb = max(1, min(nb, N))
    total = N * (N - 1) // 2
    out, a = [], 0
    for b in range(nb):
        if b == nb - 1:
            out.append((a, N - a))
            break
        target = total * (b + 1) / nb
        n = 0
        while a + n < N - (nb - 1 - b) and pairs_in(N, 0, a + n + 1) <= target:
            n += 1
        n = max(n, 1)
        out.append((a, n))
        a += n
    assert sum(n for _, n in out) == N
    return out


class Ctx:
    pass


def w(n, lo=2):
    return max(lo, len(str(n - 1)))


def write(ctx, name, text):
    assert len(text) <= LIMIT, f"{name}: {len(text)} characters > {LIMIT}"
    assert not re.search(r"[A-Za-z0-9]{160}", text), f"{name}: a run of 160 letters/digits"
    imps = len(re.findall(r"^import ", text, re.M))
    assert imps <= MAXIMPORTS, f"{name}: {imps} imports > {MAXIMPORTS}"
    assert re.search(r"^theorem ", text, re.M), f"{name}: no theorem"
    assert "native_decide" not in text
    (ctx.out / f"{name}.lean").write_text(text)
    ctx.files.append((name, len(text), imps))


# --------------------------------------------------------------------------- the files
def vmod(c):
    return f"""/-
Kissing numbers, item {c.item}: the record of one vector (Lean core only). A row x in Z^{c.d} of the
scaled file is stored as its positive parts p0..p{c.d - 1} and negative parts m0..m{c.d - 1} (x_j = p_j - m_j), with k,
the power of ten it was multiplied by. Generated by {c.gen}.
-/
namespace {c.ns}

structure V where
  ({c.fields} : Nat)
  (k : Nat)

/-- The record keeps its exponent (a theorem, so that the file builds as a computation at the table). -/
theorem k_mk ({c.fields} k : Nat) :
    (V.mk {c.fields} k).k = k := rfl

end {c.ns}
"""


def data_text(c, d, nd, s, n, rows, exps, dw):
    body = ",\n".join(
        "⟨" + ",".join([str(max(a, 0)) for a in rows[i]] + [str(max(-a, 0)) for a in rows[i]]
                       + [str(exps[i])]) + "⟩" for i in range(s, s + n))
    return (f"/-\nKissing numbers, item {c.item}: data part {d} of {nd}, rows {s}..{s + n - 1} "
            f"(counted from 0) of\n{c.src}.\n"
            f"Each row is the file's row times 10^k: positive parts p0..p{c.d - 1}, negative parts m0..m{c.d - 1}, then k.\n"
            f"Generated by {c.gen}.\n-/\nimport {c.root}{c.ns}_V\nnamespace {c.ns}\n\n"
            f"-- a list literal this long needs more than the default elaboration budget\n"
            f"set_option maxHeartbeats 0\n\n"
            f"/-- Rows {s}..{s + n - 1}. -/\ndef d{d:0{dw}d} : List V := [\n{body}]\n\n"
            f"theorem d{d:0{dw}d}_length : d{d:0{dw}d}.length = {n} := by {'decide' if n <= 100 else 'decide +kernel'}\n\n"
            f"end {c.ns}\n")


def gen_data(c, rows, exps):
    N = len(rows)
    nd = 1
    while True:  # least number of equal-row-count files whose largest stays under the data limit
        sizes = split_even(N, nd)
        dw = w(nd)
        s, ok = 0, True
        for d, n in enumerate(sizes):
            if len(data_text(c, d, nd, s, n, rows, exps, dw)) > c.data_limit:
                ok = False
                break
            s += n
        if ok:
            break
        nd += 1
        if nd > N:
            raise SystemExit("a single row does not fit in a data file under the limit")
    s = 0
    segs = []
    for d, n in enumerate(sizes):
        write(c, f"{c.ns}_D{d:0{dw}d}", data_text(c, d, nd, s, n, rows, exps, dw))
        segs.append((s, n))
        s += n
    assert s == N
    c.nd, c.dw = nd, dw
    names = [f"d{d:0{dw}d}" for d in range(nd)]   # Lean names
    mods = [f"{c.ns}_D{d:0{dw}d}" for d in range(nd)]
    level = 0
    c.data_nodes = 0
    while len(names) > c.fanout:      # join tree, only if more data files than the fanout
        level += 1
        groups = group_level(len(names), c.fanout)
        nn, nm, ns_ = [], [], []
        gw = w(len(groups), 1)
        for gi, g in enumerate(groups):
            tag = f"{gi:0{gw}d}" if level == 1 else f"{level}_{gi:0{gw}d}"
            lname, mname = f"e{tag}", f"{c.ns}_E{tag}"
            a = segs[g[0]][0]
            n = sum(segs[i][1] for i in g)
            imports = "\n".join(f"import {c.root}{mods[i]}" for i in g)
            expr = " ++ ".join(names[i] for i in g)
            lens = ", ".join(f"{names[i]}_length" for i in g)
            text = (f"/-\nKissing numbers, item {c.item}: data parts joined, rows {a}..{a + n - 1} "
                    f"(counted from 0).\nGenerated by {c.gen}.\n-/\n{imports}\nnamespace {c.ns}\n\n"
                    f"/-- Rows {a}..{a + n - 1}. -/\ndef {lname} : List V := {expr}\n\n"
                    f"theorem {lname}_length : {lname}.length = {n} := by simp [{lname}, {lens}]\n\n"
                    f"end {c.ns}\n")
            write(c, mname, text)
            c.data_nodes += 1
            nn.append(lname); nm.append(mname); ns_.append((a, n))
        names, mods, segs = nn, nm, ns_
    c.top_data_names, c.top_data_mods = names, mods


def vecs_text(c):
    d, N = c.d, c.N
    DP = " +\n    ".join(f"u.p{i} * v.p{i} + u.m{i} * v.m{i}" for i in range(d))
    DM = " +\n    ".join(f"u.p{i} * v.m{i} + u.m{i} * v.p{i}" for i in range(d))
    imports = "\n".join(f"import {c.root}{m}" for m in c.top_data_mods)
    rows_expr = " ++ ".join(c.top_data_names)
    return f"""/-
Kissing numbers, item {c.item}: the rows and the check (Lean core only).
Source: {c.src}.
`rows` lists the {N} rows of the file in order, row i multiplied by 10^k (the record's `k`), as records `V`
(coordinate j is p_j - m_j). For x = p - m and y = p' - m' the dot product x.y is `dotP u v - dotM u v`,
both in Nat, and `okP` is the pair condition: x.y <= 0, or 4 (x.y)^2 <= |x|^2 |y|^2.
Generated by {c.gen}.
-/
{imports}
namespace {c.ns}

def rows : List V := {rows_expr}

/-- The same-sign part of the dot product. -/
def dotP (u v : V) : Nat :=
    {DP}

/-- The opposite-sign part of the dot product. -/
def dotM (u v : V) : Nat :=
    {DM}

/-- The squared norm (equal to |x|^2 when `dotM u u = 0`, which `basicOK` checks). -/
def nrm (u : V) : Nat := dotP u u

/-- The pair test for x.y = P - M: P <= M, or 4 (P - M)^2 <= n1 n2. -/
def okP (P M n₁ n₂ : Nat) : Bool := decide (P ≤ M) || decide (4 * ((P - M) * (P - M)) ≤ n₁ * n₂)

/-- Each row with its squared norm. -/
def withN : List (V × Nat) := rows.map fun v => (v, nrm v)

def tailsFrom {{α : Type}} : List α → List (α × List α)
  | [] => []
  | u :: us => (u, us) :: tailsFrom us

/-- One row against every later row. -/
def R (r : (V × Nat) × List (V × Nat)) : Bool :=
  r.2.all fun w => okP (dotP r.1.1 w.1) (dotM r.1.1 w.1) r.1.2 w.2

def rowsList : List ((V × Nat) × List (V × Nat)) := tailsFrom withN

/-- {N} rows; in each, no coordinate has both parts positive (`dotM u u = 0`) and the squared norm
is positive, so the row is non-zero. -/
def basicOK : Bool :=
  (rows.length == {N}) && rows.all (fun u => (dotM u u == 0) && decide (0 < dotP u u))

theorem basicOK_true : basicOK = true := by decide +kernel

theorem all_take_add {{α : Type}} (l : List α) (f : α → Bool) (a n m : Nat)
    (h1 : ((l.drop a).take n).all f = true) (h2 : ((l.drop (a + n)).take m).all f = true) :
    ((l.drop a).take (n + m)).all f = true := by
  rw [List.take_add, List.all_append, h1, List.drop_drop]
  simpa using h2

theorem all_drop_add {{α : Type}} (l : List α) (f : α → Bool) (a n : Nat)
    (h1 : ((l.drop a).take n).all f = true) (h2 : (l.drop (a + n)).all f = true) :
    (l.drop a).all f = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, h1, List.drop_drop]
  simpa using h2

end {c.ns}

#print axioms {c.ns}.basicOK_true
"""


BLOCK = """/-
Kissing numbers, item {item}: pair check, rows {a}..{b} (counted from 0) against all later rows
({pairs} pairs). Generated by {gen}.
-/
import {root}{ns}_Vecs
namespace {ns}

theorem blk{j} : {stmt} := by decide +kernel

end {ns}

#print axioms {ns}.blk{j}
"""


def nm_tag(nm):
    """blk07 -> 07 ; part3 -> 3 ; part2_05 -> 2_05"""
    return re.sub(r"^(blk|part)", "", nm)


def fold_proof(children, last, final_name=None):
    """Lean `have` lines folding consecutive segments children = [(proof name, a, n)] from the right, with the
    take form (all_take_add), or the drop form (all_drop_add) when the last segment runs to the end.
    Returns (lines, name of the proof of the whole segment)."""
    lines = []
    name, _, n_cur = children[-1]
    for idx in range(len(children) - 2, -1, -1):
        nm, a, n = children[idx]
        h = final_name if (idx == 0 and final_name) else f"h{nm_tag(nm)}"
        if last:
            lines.append(f"  have {h} := all_drop_add rowsList R {a} {n} {nm} {name}")
        else:
            lines.append(f"  have {h} := all_take_add rowsList R {a} {n} {n_cur} {nm} {name}")
        name, n_cur = h, n + n_cur
    return lines, name


def gen_tree(c, blocks):
    """Blocks -> combiner tree. Returns the top nodes (dicts with name, mod, a, n, last)."""
    nb = len(blocks)
    cur = [dict(name=f"blk{j:0{c.bw}d}", mod=f"{c.ns}_B{j:0{c.bw}d}", a=a, n=n, last=(j == nb - 1), lo=j, hi=j)
           for j, (a, n) in enumerate(blocks)]
    level = 0
    c.comb_levels = []
    while True:
        level += 1
        groups = group_level(len(cur), c.fanout)
        gw = w(len(groups), 1)
        nxt = []
        for gi, g in enumerate(groups):
            ch = [cur[i] for i in g]
            tag = f"{gi:0{gw}d}" if level == 1 else f"{level}_{gi:0{gw}d}"
            last = ch[-1]["last"]
            a0 = ch[0]["a"]
            total = sum(x["n"] for x in ch)
            lines, top = fold_proof([(x["name"], x["a"], x["n"]) for x in ch], last)
            stmt = (f"(rowsList.drop {a0}).all R = true" if last
                    else f"((rowsList.drop {a0}).take {total}).all R = true")
            proof = ("\n".join(lines) + "\n" if lines else "") + f"  exact {top}"
            imports = "\n".join(f"import {c.root}{x['mod']}" for x in ch)
            rng = f"rows {a0}..{c.N - 1}" if last else f"rows {a0}..{a0 + total - 1}"
            nm = f"part{tag}"
            lo, hi = ch[0]["lo"], ch[-1]["hi"]
            text = (f"/-\nKissing numbers, item {c.item}: blocks {lo}..{hi} combined: {rng} against all "
                    f"later rows.\nGenerated by {c.gen}.\n-/\n{imports}\nnamespace {c.ns}\n\n"
                    f"theorem {nm} : {stmt} := by\n{proof}\n\nend {c.ns}\n\n#print axioms {c.ns}.{nm}\n")
            write(c, f"{c.ns}_C{tag}", text)
            nxt.append(dict(name=nm, mod=f"{c.ns}_C{tag}", a=a0, n=total, last=last, lo=lo, hi=hi))
        c.comb_levels.append(len(nxt))
        cur = nxt
        if len(cur) <= MAXIMPORTS - 1:   # the main file imports Mathlib and these
            return cur


def main_text(c, top):
    tmpl = (Path(__file__).with_name("kissing_main_template.lean")).read_text()
    if len(top) == 1:
        rowsall = f"  have h := {top[0]['name']}"
    else:
        lines, _ = fold_proof([(t["name"], t["a"], t["n"]) for t in top], True, "h")
        rowsall = "\n".join(lines)
    cz_items = [f"(u.p{i} : ℤ) - u.m{i}" for i in range(c.d)]
    chunks = [", ".join(cz_items[i:i + 4]) for i in range(0, c.d, 4)]
    cz = "  ![" + ",\n    ".join(chunks) + "]"
    nb = len(c.blocks)
    last_b = f"{c.ns}_B{nb - 1:0{c.bw}d}"
    if c.comb_levels == [1]:
        comb = f"{c.ns}_C0"
    elif c.comb_levels == [2]:
        comb = f"{c.ns}_C0 and {c.ns}_C1"
    else:
        lv = len(c.comb_levels)
        comb = (f"a tree of {sum(c.comb_levels)} combiner files ({c.ns}_C{0:0{len(str(c.comb_levels[0] - 1)) if c.comb_levels[0] > 1 else 1}d} .. on the first level; "
                f"{lv} level{'s' if lv > 1 else ''}, each file importing at most {c.fanout})")
    kt = (f"The kernel checks `basicOK` ({c.ns}_Vecs) and every pair in {nb} blocks ({c.ns}_B{0:0{c.bw}d} .. {last_b}, "
          f"combined in\n{comb}) by `decide +kernel`, in Nat arithmetic.")
    note = f"\n({c.note})" if c.note else ""
    rep = {"ITEM": c.item, "D": str(c.d), "N": str(c.N), "NS": c.ns, "SRC": c.src, "NOTE": note,
           "GEN": c.gen, "KERNELTEXT": kt, "TOOLCHAIN": TOOLCHAIN, "CZ": cz, "ROWSALL": rowsall,
           "COMBIMPORTS": "\n".join(f"import {c.root}{t['mod']}" for t in top)}
    out = tmpl
    for k, v in rep.items():
        out = out.replace(f"@{k}@", v)
    assert not re.findall(r"@[A-Z0-9]+@", out), re.findall(r"@[A-Z0-9]+@", out)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("input")
    ap.add_argument("outdir")
    ap.add_argument("--dim", type=int, required=True)
    ap.add_argument("--prefix", required=True, help="module prefix and Lean namespace, e.g. KN12")
    ap.add_argument("--pairs-per-block", type=int, default=23500, help="mean pairs per block (default 23500)")
    ap.add_argument("--field", choices=["rational", "sqrt2"], default="rational")
    ap.add_argument("--sha256", help="assert this SHA-256 of the input file")
    ap.add_argument("--source", help="source description for the headers (\\n allowed); default: file name and SHA-256")
    ap.add_argument("--source-note", default="", help="extra parenthetical for the main header")
    ap.add_argument("--item", help="item label in headers, default <dim>-lower")
    ap.add_argument("--import-root", default="LongTable", help="module root the files are imported under")
    ap.add_argument("--fanout", type=int, default=10, help="max imports of a data-join or combiner file (<= 10)")
    ap.add_argument("--data-limit", type=int, default=23000, help="max characters of a data file (<= 24000)")
    ap.add_argument("--gen-name", default="gen_kissing.py", help="generator name written into the headers")
    ap.add_argument("--exact-check", action="store_true", help="Python check of every pair with integers (slow if N>2000)")
    ap.add_argument("--skip-check", action="store_true", help="skip the Python cross-check (not recommended)")
    ap.add_argument("--n", type=int, help="assert the number of vectors")
    a = ap.parse_args()
    assert 2 <= a.fanout <= MAXIMPORTS and a.data_limit <= LIMIT
    assert re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", a.prefix)
    c = Ctx()
    c.out = Path(a.outdir)
    c.files = []
    c.d, c.ns, c.fanout, c.data_limit = a.dim, a.prefix, a.fanout, a.data_limit
    c.item, c.gen = a.item or f"{a.dim}-lower", a.gen_name
    c.root = a.import_root + "." if a.import_root else ""
    c.note = a.source_note
    toks, sha = read_tokens(a.input, a.dim)
    if a.field == "sqrt2":
        pairs = [[parse_sqrt2(t) for t in row] for row in toks]
        sys.exit(sqrt2_stop(pairs, sha))
    if a.sha256:
        assert sha == a.sha256, "SHA-256 mismatch"
    c.N = len(toks)
    if a.n is not None:
        assert c.N == a.n, f"{c.N} vectors, expected {a.n}"
    c.src = (a.source.replace("\\n", "\n") if a.source else f"{Path(a.input).name}, SHA-256 {sha}")
    c.fields = " ".join(f"p{i}" for i in range(c.d)) + " " + " ".join(f"m{i}" for i in range(c.d))
    rows, exps = scale_rows(toks)
    bad, ntests = ([], 0)
    if not a.skip_check:
        bad, ntests = check_python(rows, a.exact_check)
        assert not bad, f"{len(bad)} failing pairs, first: {bad[:5]}"
    c.out.mkdir(parents=True, exist_ok=True)
    write(c, f"{c.ns}_V", vmod(c))
    gen_data(c, rows, exps)
    write(c, f"{c.ns}_Vecs", vecs_text(c))
    total = c.N * (c.N - 1) // 2
    nb = max(1, round(total / a.pairs_per_block))
    c.blocks = balanced_blocks(c.N, nb)
    nb = len(c.blocks)
    c.bw = w(nb)
    for j, (aa, n) in enumerate(c.blocks):
        stmt = (f"(rowsList.drop {aa}).all R = true" if j == nb - 1
                else f"((rowsList.drop {aa}).take {n}).all R = true")
        write(c, f"{c.ns}_B{j:0{c.bw}d}", BLOCK.format(item=c.item, a=aa, b=aa + n - 1, j=f"{j:0{c.bw}d}",
              pairs=pairs_in(c.N, aa, n), gen=c.gen, root=c.root, ns=c.ns, stmt=stmt))
    top = gen_tree(c, c.blocks)
    write(c, c.ns, main_text(c, top))
    manifest = {"source_sha256": sha, "exps": exps,
                "blocks": [{"first_row": aa, "rows": n, "pairs": pairs_in(c.N, aa, n)} for aa, n in c.blocks],
                "python_failing_pairs": len(bad)}
    (c.out / "blocks.json").write_text(json.dumps(manifest, indent=1) + "\n")
    (c.out / "manifest.json").write_text(json.dumps({
        "dim": c.d, "n": c.N, "prefix": c.ns, "source_sha256": sha, "data_files": c.nd, "data_join_files": c.data_nodes,
        "blocks": nb, "combiner_levels": c.comb_levels, "pairs_total": total, "fanout": c.fanout,
        "python_exact_pair_tests": ntests,
        "files": [{"name": n, "chars": ch, "imports": im} for n, ch, im in c.files]}, indent=1) + "\n")
    print(f"{c.N} vectors in R^{c.d}: {len(c.files)} files ({c.nd} data, {c.data_nodes} data-join, {nb} blocks, "
          f"combiners per level {c.comb_levels}, main); python check: 0 failing pairs, {ntests} exact pair tests; "
          f"max file {max(ch for _, ch, _ in c.files)} chars")


def sqrt2_stop(pairs, sha):
    """Q(sqrt 2) input: parse, scale rows to Z[sqrt 2] by 10^k, check exactly in Python, then stop (no Lean)."""
    N = len(pairs)
    ints = []
    for row in pairs:
        k = 0
        while any((x * 10 ** k).denominator != 1 or (y * 10 ** k).denominator != 1 for x, y in row):
            k += 1
        ints.append([(int(x * 10 ** k), int(y * 10 ** k)) for x, y in row])

    def dot(u, v):  # (A, B) stands for A + B sqrt2
        return (sum(p * p2 + 2 * q * q2 for (p, q), (p2, q2) in zip(u, v)),
                sum(p * q2 + q * p2 for (p, q), (p2, q2) in zip(u, v)))

    def sgn(A, B):  # sign of A + B sqrt 2
        if A >= 0 and B >= 0:
            return 0 if A == B == 0 else 1
        if A <= 0 and B <= 0:
            return -1
        return 1 if (A > 0) == (A * A > 2 * B * B) else -1

    bad = 0
    nr = [dot(u, u) for u in ints]
    for i in range(N):
        for j in range(i + 1, N):
            g = dot(ints[i], ints[j])
            if sgn(*g) > 0:
                g2 = (4 * (g[0] ** 2 + 2 * g[1] ** 2), 8 * g[0] * g[1])
                ni, nj = nr[i], nr[j]
                pr = (ni[0] * nj[0] + 2 * ni[1] * nj[1], ni[0] * nj[1] + ni[1] * nj[0])
                if sgn(pr[0] - g2[0], pr[1] - g2[1]) < 0:
                    bad += 1
    print(f"Q(sqrt 2) input: {N} vectors parsed; exact Python check: {bad} failing pairs; sha256 {sha}")
    print("The Lean side for Q(sqrt 2) is not generated by this version of the tool.", file=sys.stderr)
    return 1 if bad else 2


if __name__ == "__main__":
    main()
