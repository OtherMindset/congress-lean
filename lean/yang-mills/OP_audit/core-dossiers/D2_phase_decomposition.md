# Dossier 2: phase decomposition

Source: yang-mills-group/OpenAI-YM-20261028 at commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464 (Apache-2.0; its LICENSE and NOTICE are copied here as UPSTREAM-LICENSE and UPSTREAM-NOTICE). All paths are relative to that repository. Lean excerpts are verbatim, with two exceptions: where a structure is shown on one line, its fields are joined with `;`, and `...` marks omitted binders. Proofs are omitted.

## 1. OpenAI's claim (README.md, line 12)

> "Integrating the character correlations gives the unselected Wilson limit. The character measure has full support and the separated correlations vary continuously with the character."

## 2. Lean statements

`YM/EveryPhase/Extension.lean:75`
```lean
theorem all_characters : ∃ L : Almanac F, Completed F L
```
with `variable (F : Final C f S)` (line 73). Fields of `Completed`, at `Extension.lean:51`, that bear on the claim:
```lean
  euclid (i) : (L.chambers i).UniqueHeat
  depends (n : ℕ) (v : Fin n → S.Union) (g : Joint n) : Continuous fun i => (L.contours i).world.W n v g
  at_words (v : C.book.Word) (hv : Word.distinct v) : (∫ i,
    (F.α.ensemble i).expect v ∂F.α.space.μ) = S.expect v
  at_boundary (n : ℕ) (v : Fin n → S.Union) (g : Joint n) :
    (∫ i, (L.contours i).world.W n v g ∂F.α.space.μ)=F.B.world.W n v g
```
The other fields are `isTheory`, `into_onto`, `mink`, `light`, `heat`, `commutant` and `continued_stress`: reconstruction, spectral bounds and stress transport in each phase.

`at_words` is proved by `YM/Phase/Mixture.lean:113`:
```lean
theorem barycenter (T : R.X → Table L) (hv : R.Out) (ht : ∀ i, R.receives (T i) i) (he : S.Homogeneous)
    (q : L.Word) (h : distinct q) : (∫ i, (T i).expect q ∂R.μ) = S.expect q
```
The handoff cites `Mixture.lean:93–101`; those lines fall inside the helper `place_exists` (93–111). `at_boundary` is proved by `YM/EveryPhase/Barycenter.lean:75` (`barycenter`).

## 3. Definitions closure (statement level), all in `YM/Phase/Mixture.lean` unless noted

- `:65`
  ```lean
  structure Resolution where
    X : Type
    [metric : MetricSpace X]; [sets : MeasurableSpace X]; [borel : BorelSpace X]; [compact : CompactSpace X]
    μ : Measure X
    character (x : X) : P.algebra →⋆ₐ[ℂ] ℂ
  ```
- `:78`
  ```lean
  structure Out : Prop where
    abelian (x y : P.algebra) : x*y=y*x
    normalized : IsProbabilityMeasure R.μ
    support : R.μ.IsOpenPosMeasure
    onto : Function.Bijective R.character
    values (x) : Continuous (R.character x)
    weak (p : P.algebra) : Continuous (fun x => R.character x p)
    ground (p : P.algebra) : (∫ x, R.character x p ∂R.μ) = inner ℂ V.omega0 (p.val V.omega0)
  ```
- `:89`
  ```lean
  def receives (R : P.Resolution) (T : Table L) (i : R.X) :=
      ∀ (w : L.Word), distinct w → ∀ (s : E4) (d : ℝ≥0) (h : Slab timeAxis d (carry w s)),
        T.expect w = R.character i (P.slot _ _ h)
  ```
- `:46` `def atom (w : L.Word) (d : ℝ≥0) : V.VacuumOp := V.D.orthogonalProjectionOnto.comp ((P.place d w).comp V.D.subtypeL)`
- `:48` `def generators : Set V.VacuumOp := {A | ∃ (w : L.Word) (d : ℝ≥0), Slab timeAxis d w ∧ A=P.atom w d}`
- `:54` `def algebra : StarSubalgebra ℂ V.VacuumOp := (StarAlgebra.adjoin ℂ P.generators).topologicalClosure`
- `:56` `def slot`, the atom as an element of `P.algebra`.
- `:59` `insertValue`: `inner ℂ V.omega0 ((P.slot w d h).val V.omega0) = S.expect w`
- `:26–28` `H := C.GNS.H`, `D := C.flow.ground` (the time-invariant subspace) and `VacuumOp := C.D →L[ℂ] C.D`.
- `:30` `omega := C.GNS.plant (air a)` and `:32` `omega0`, the vacuum as an element of `D`.
- `:35` `def UniqueHeat : Prop := ∀ v : C.D, ∃ z : ℂ, z • C.omega0=v`
- `:127`
  ```lean
  structure Selection (B : Table L) where
    room : Chamber B timeAxis
    unselected : Spread room
    space : unselected.Resolution
    ensemble : space.X → Table L
    atPoint : space.X
    leaps : Chamber (ensemble atPoint) timeAxis
    slabs : Spread leaps
  ```
- `:136`
  ```lean
  structure Selection.Certificate {P : DiffPlan S} (R : S.Rotation) (J : S.Stress) (C : Selection S) : Prop where
    lengths : Spread.Laws C.unselected P
    still : ∀ x : C.room.D, ∀ i, C.room.flow.U i x = x
    decomposition : C.space.Out
    chosen (i) : C.space.receives (C.ensemble i) i
    states (i) : (C.ensemble i).Hierarchy
    sym i : R.Oriented (C.ensemble i)
    retains i d : (C.ensemble i).null d=S.null d
    coordinates i : P.Inclusions (C.ensemble i)
    calculus i : P.Derivatives (C.ensemble i)
    flux i : Table.StressLaws (C.ensemble i) J P.deriv R.lie
    goes : Spread.Laws C.slabs P
    heat : C.leaps.UniqueHeat
  ```

Defined in other files:
- `YM/OS/Dynamics.lean:57` `structure Chamber (S : Table L) (a : Axis)`, with fields `GNS : Schwinger S a`, `flow : Semigroup GNS.H a`, `atBirth` and `across`.
- `YM/OS/Slabs.lean:101` `structure Spread (V : Chamber S a)`, with fields `place (d) (w) : V.GNS.H.Op` and `reads`.
- `Slabs.lean:19` `def Slab (d : ℝ≥0) (w : L.Word) := 0<d ∧ Positive w a ∧ ∀ p ∈ w, p.1 a < (d:ℝ)`
- `YM/Euclid/Words.lean:34` `def distinct (w : L.Word) := positions w ∈ conf _`
- `Words.lean:93` `def expect (w : L.Word) := S.read (positions w) (tokens w)`
- `YM/Euclid/Table.lean:86` `def Homogeneous := ∀ n (x : Points n), x ∈ conf n → ∀ (s : E4) (v : Fin n → L.Token), S.read (Points.across s x) v = S.read x v`
- `YM/Spec/Closed.lean:45` `structure Materializes ... where transport : Locals X h; phase : OS.Selection.Certificate (P := X.derivatives) X.turns X.energy Y`
- `Closed.lean:64` `Final` (fields listed in Dossier 1). The phase data is `F.α : OS.Selection S` and `F.phase : Materializes F.sector F.α F.room.kernel.spin`.

Not expanded here: `Almanac` (`YM/EveryPhase/Pack.lean:117`), `Joint` (`YM/Distribution/Product.lean:123`), `S.Union` (`YM/Euclid/Union.lean:24`), `Contour` and `.world.W`, `Spread.Laws`, `Rotation.Oriented`, `Table.StressLaws`, `null`, `Inclusions`, `Derivatives`, `Hierarchy`, `carry`, `Positive`, `conf`, `Schwinger`, `Semigroup.ground`.

## 4. Hypotheses and where they are discharged

`all_characters` has the single hypothesis `F : Final C f S`. Inside its proof (Extension.lean:79–80), `barycenter` receives three things:
- `F.phase.phase.decomposition` (`Out`);
- `F.phase.phase.chosen` (`receives`);
- `F.room.kernel.translations`, which gives `S.Homogeneous` from `Seed.kernel : S.Hierarchy`.

The certificate is a field of `Final`. It is constructed with the `Final` witness:
- at `YM/Pert/Construction.lean:21` (`withFinal`), which gets `obtain ⟨α, hα⟩ := he.cleanse T.locality` at line 29;
- `he` comes from `Bid.Looms ... Work.B01.answer … Work.B18.answer` (lines 25–28);
- `withFinal` is called from `RG17/Joint.lean:88`, inside `extractible17` (Dossier 3).

`Work.B01.answer` … `Work.B18.answer` are theorems, not axioms (e.g. `YM/Work/B01.lean:50`). So no part of the certificate is carried at the headline. Whether `Out` is proved non-trivially is a question about `Bid.Looms`/`cleanse`. The usage table marks `Selection.Certificate` and `Out.ground` as reached by headlines.

## 5. The three questions for this component

**(i) Statement drift.**
- "Integrating the character correlations gives the unselected Wilson limit" matches `at_words`, but only for `distinct` words (positions in `conf`, i.e. non-coincident points). `at_boundary` gives the same identity for the boundary (Wightman) functions of `F.B`.
- `S` is the extracted table. It is tied to the Wilson lattice by `Seed.ordered` (Dossier 3), so "unselected Wilson limit" means `S` along the refined order.
- "Full support" matches `Out.support : IsOpenPosMeasure`.
- "Separated correlations vary continuously with the character" matches `Completed.depends` (continuity in `i` of `(L.contours i).world.W`) and `Out.weak`.
- The README's "character measure" is `F.α.space.μ` on the compact metric space `X`, which `Out.onto` puts in bijection with the *-characters of `P.algebra`.
- We find no drift. A post should state the restriction to distinct words explicitly.

**(ii) Vacuous or trivially satisfied hypotheses.**
- `Out` is satisfiable trivially when `X` is a single point (μ a Dirac mass), provided `P.algebra` has exactly one *-character. That is the one-phase case, not a defect, but it means `Out` alone does not force more than one phase.
- `Selection.atPoint` is any point of `X`. Nothing in the Lean picks it out: `leaps`, `slabs` and `heat` are data and conditions attached to it, and `Completed.euclid` gives `UniqueHeat` for every phase.
- `abelian` asks that the closed *-algebra generated by the vacuum-compressed slab operators be commutative. Questions for the checker: is this proved from reflection positivity and time invariance (`still`), or supplied?
- In `barycenter`, `ht : ∀ i, R.receives (T i) i` relates every phase's table to the character at that phase. Combined with `ground`, it yields the mixture identity in a few lines (Mixture.lean:115–117). So the identity's content lies entirely in `Out.ground` and `receives`.

**(iii) Where the content comes from.**
- The mixture identity is structural once `Out` and `receives` hold: integrate characters and apply `ground`, `insertValue` and translation invariance.
- Its content therefore comes from how `cleanse` (Construction.lean:29) builds the `Resolution` from the GNS chamber of `S`. That is OS/GNS structure on the extracted table, not lattice or RG data directly.
- This agrees with the Lab's audit Session 1 (#mwxhiept-bud1d4): the selected phase is tied to the Wilson limit chiefly through `receives` and `ground` (the mixture identity). The certificate also gives `retains` (same null spaces as S), `states` and `flux`, and Dossier 1's `tagline` uses `chosen` and `still`.
- To be confirmed by the checker: that `ensemble i` is *defined* from the character `i` (so `receives` is by construction), and whether `X` can be shown to have more than one point for the actual witness. The latter is the one-phase question, PR #18, `OP_onephase`; see the dead routes in the handoff.
