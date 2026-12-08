# Dossier 1: trace asymptotic

Source: yang-mills-group/OpenAI-YM-20261028 at commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464 (Apache-2.0; its LICENSE and NOTICE are copied here as UPSTREAM-LICENSE and UPSTREAM-NOTICE). All paths are relative to that repository. Lean excerpts are verbatim, with two exceptions: where a structure is shown on one line, its fields are joined with `;`, and `...` marks omitted binders. Proofs are omitted.

## 1. OpenAI's claim (README.md, line 14)

> "A centered grade-four field has a two-point function with a positive short-distance coefficient of three times the real Lie-algebra dimension divided by π⁴, after multiplication by r⁸ log²(1/r)."

## 2. Lean statement

`YM/TraceExtension/Verse/Cape.lean:77`
```lean
lemma outside (h:G.Simple)(H:Gallery C f): EuclideanAsymptotic F (award G)
```
Section variables (Cape.lean:9): `{G: Gauge} {C: Family G} ... {f:Extraction.Order} {S:Table C.book} (F:Final C f S)`.

`YM/TraceExtension/Chart/Line.lean:41`
```lean
structure Gallery (C:Family G) (F:Extraction.Order): Prop where
    lead : ∀ (S:Table C.book)(X:Seed C F S)(T: Spec.Algebra S),Locals T X.kernel.spin→∃ (𝓛:Ultrafilter (ℕ×ℕ))(Z:Arch C)(a:(Climb.Bel C.book).Hierarchy), ((𝓛:Filter _) ≤ F.fuse) ∧ steep 𝓛 Z ∧ PostT C.path.levels ∧
          (∀ (J:Scaling S),StarPath F a J X.kernel 𝓛 → ∀ w Y,Gondola F a J 𝓛 w Y→ Scribe F J w Z T 𝓛 X.kernel a) ∧
          ∀ (s:ℕ→ℝ), Tendsto s atTop (𝓝 0) → (∀ i,0 < s i) → ∃ f:ℕ→ℕ, StrictMono f∧ ∃ J:Scaling S,J.r = s ∘ f ∧ ∃ V,Scribe F J V Z T 𝓛 X.kernel a
```
`Gallery` is proved by `gang` at `YM/TraceExtension/Chart/Line.lean:49`. The handoff cites line 57, but that line is `end issuing`.

## 3. Definitions closure (statement level)

The quantity:
- `YM/TraceExtension/LogScaling.lean:74` (lines 74–75, joined here)
  `def EuclideanAsymptotic (F : Spec.Final C f S) (A : ℝ) : Prop := Tendsto (fun s : ℝ => ((s^8 * (Real.log s⁻¹)^2):ℝ) • euclidean F s) (𝓝[>] 0) (𝓝 (A:ℂ))`
- `YM/TraceExtension/WilsonTrace.lean:53` `def euclidean (r : ℝ) := S.useAt (selected F) (opposed r) fun _ => ⟨4,center F⟩`
- `WilsonTrace.lean:47` `abbrev selected := F.α.ensemble F.α.atPoint`
- `WilsonTrace.lean:48` `def center := theta (selected F) F.sector.energy`
- `WilsonTrace.lean:51` `def opposed (r : ℝ) : Points 2 := place (0:SpacePoints 2) (pairH (r/2))`
- `YM/TraceExtension/Damping.lean:23` `def pairH (s : ℝ) : Heights 2 := Bid.bothH (n := 1) (m := 1) (fun _ => s) (fun _ => s)`
- `YM/TraceExtension/Centered.lean:64` `def theta (T : Table L) (J : Stress S) : S.Field 4 := centerIn S T (stressTrace J)`

The constant:
- `YM/TraceExtension/Verse/Day.lean:41` `def award (G:Gauge):=12*(d2 G^ (2:ℕ)/b0 G^ (2:ℕ))*G.lieDim/Real.pi^4`
- `YM/TraceExtension/Chart/Nectar.lean:62` `abbrev d2 (G:Gauge):=forceR G`
- `Nectar.lean:60` `abbrev b0(G:Gauge):= 11*G.casimir/(48*Real.pi^2)`
- `YM/TraceExtension/Chart/Laurel.lean:40` `abbrev forceR(G:Gauge):= -G.slopeConstant/4`
- `YM/Gauge/Colors.lean:184` `def slopeConstant : ℝ := 11 * G.casimir / (24 * Real.pi ^ 2)`

  So d2/b0 = −1/2, the Casimir cancels, and award = 3·lieDim/π⁴. `TraceBridge.lean:24` (`award_eq`) proves exactly this for a simple group.
- `YM/TraceExtension/Verse/Day.lean:39` `abbrev clue (s:ℝ):= s^8*(Real.log s⁻¹)^ (2:ℕ)`

The container: `YM/Spec/Closed.lean:64`
```lean
structure Final (C : Family G) (f : Order) (S : Table C.book) where
  calibration : Calibrated C
  room : Seed C f S
  sector : Algebra S
  α : OS.Selection S
  phase : Materializes sector α room.kernel.spin
  B : Contour S
  A : Contour S
  action : Wightman S
  realization : Relativistic sector α B A action room.kernel.spin
```
`Closed.lean:20` `structure Seed (C : Family G) (f : Order) (S : Table C.book) : Prop where cutoff : C.Makes; ordered : f.Ordered C S; generic : f.PointLimits C S; kernel : S.Hierarchy; copies : CellHyp C f; corrected : RankWidths C f S`

Where `Gallery` gets its content: `YM/TraceExtension/Chart/Time.lean:52`
```lean
structure Scribe (Q: Extraction.Order)(J:Scaling S)(V:∀ i,Vane C i)(Z:Arch C)(A':Spec.Algebra S) (𝓛: Ultrafilter (ℕ×ℕ)) (H':S.Hierarchy)(H:(Climb.Bel C.book).Hierarchy): Prop where
    grows: Tendsto (BQ Z V) atTop atTop
    clock:Tendsto (fun i=>LogZoom J i/BQ Z V i) atTop (𝓝 G.slopeConstant⁻¹)
    meters : ∃ Y,Gondola Q H J 𝓛 V Y
    monorail: StarPath Q H J H' 𝓛
    gallery(T:Table C.book)(h:T.Hierarchy): T.respects S → ∃ d e:ℕ→ℝ,(∀ᶠ i in atTop,(J.U i 4).symm ((J.r i)^(4:ℕ) • TraceExtension.theta T A'.energy)=ScalarP C (![e i,d i])) ∧ Tendsto (fun i=> (BQ Z V i)*d i) atTop (𝓝 (d2 G)) ∧ Tendsto (fun i=>BQ Z V i*e i) atTop (𝓝 0)
    main : Tendsto (fun k=>Year J k (Next.UVStress.reCenter S A'.energy)) atTop (𝓝 (Shelves.materialB C none))
    goal (T:Table C.book): Tendsto (ZoomValue J (BQ Z V) (TraceExtension.theta T A'.energy)) atTop (𝓝 ((4*d2 G) • OScale C.book))
```
Not expanded here (the next layer down): `S.useAt` (the two-point read itself), `centerIn` (`YM/TraceExtension/Centered.lean:63`), `stressTrace`, `G.Simple`, `Order.fuse`, `Climb.Bel`, `Vane`, `Seed`, `Spec.Algebra`, `Locals` (Closed.lean:34), `Arch`, `steep`, `PostT`, `Scaling`, `StarPath`, `Gondola`, `BQ`, `LogZoom`, `ZoomValue`, `OScale`, `ScalarP`, `Year`, `reCenter`, `Shelves.materialB`, `Table.respects`. A full closure, recursed to Mathlib, reaches tens of thousands of declarations, so it does not fit a dossier.

## 4. Hypotheses and where they are discharged

`outside` has two hypotheses.
- `h : G.Simple`. Discharged from `hg : g.IsSimple` through `GaugeGroup.coreSimple` (WilsonBridge.lean:12).
- `H : Gallery C f`. The chain is as follows:
  - `YM/TraceExtension/Belfry.lean:31` `crest_ready` applies `outside` to give `Crest.at_length`.
  - `YM/R2I/Campaign/Accepted.lean:153–154` defines `hR := Trace.Target.assembled F h (Trace.arenaT F h (Trace.crest_ready F h (H.gallery f)))`.
  - `H.gallery` is `Funded.gallery` (Accepted.lean:93), which projects the `Attentive` field (Accepted.lean:62). `Attentive` (`YM/R2I/Campaign/Clock.lean:40`) packages `∀ f, CompleteWeak Z f ∧ Trace.Over.Gallery Z f` for the run's family.
  - The `Gallery` conjunct is proved at `YM/Integration/RG05Preconstruction/Bardo.lean:81` by `Trace.Over.gang`. That this is the instance on the headline path rests on the usage table: `gang`'s immediate user there is `RG05Joint.plentifulWithPrediction` (status "used"). The other callers of `gang` are "outside". We did not trace each step from `constructionRun` to `plentifulWithPrediction`.
  - `Funded` for the headline comes from `YM/Independent/ConstructionRun.lean:14` (`constructionRun`).

  So `Gallery` is not a carried assumption at the headline. The hypotheses `gang` receives at Bardo.lean:81 include the following lattice and RG facts about the run (the call also passes `hM`, `hS0`, `hq`, `hS`, `hS.costs.night`, `ht'` and `hU`):
  - `htF : Trace.Terrace.Sceptre C K'` (Bardo.lean:78, from `Quince.attain`). `Sceptre`, at `YM/TraceExtension/Terrace/Knell.lean:62`, gives per-scale bounds along `C.path.levels`: `step` for labels of degree d≤5, and `bias` for every d above `C.ref d`.
  - `hT`, a `Trace.Margin.Grant` (Bardo.lean:80, from `Trace.Margin.agenda`). `Grant`, at `YM/TraceExtension/Margin/Stand.lean:16`, gives `WorthB` bounds on `C.path.rep` at each scale, eventually along the ultrafilter.
  - `hΓ : supportQ` (Bardo.lean:72–73, from the support exponent ≥100).
  - `hL : 𝓛 ≤ F.fuse` (Bardo.lean:79, from `Ultrafilter.exists_le`).
  - `Moonlit` (`Margin.honor`), and `hr` from `Q i ≥ 2`.
- The headline consumes the result as `Headline.TraceExclusions.shortDistance` (`YM/Nonperturbative/HeadlineSpec.lean:92`). That field has the same `Tendsto` form as `EuclideanAsymptotic`, and `TraceBridge.lean:35` (`publicTrace`) turns it into the public `TraceTest.shortDistance` (ChallengeSpec.lean:173).

## 5. The three questions for this component

**(i) Statement drift.** The README speaks of "a centered grade-four field". In the Lean, that field is `theta (selected F) F.sector.energy`: the stress trace, centered in the selected phase `F.α.ensemble F.α.atPoint`. The two-point function is taken at `opposed r`, the pair `place 0 (pairH (r/2))`. The limit is along `𝓝[>] 0` and is multiplied by s⁸ log²(1/s). The constant `award` equals 3·lieDim/π⁴ by `award_eq`. On our reading, the prose matches the Lean.

Points for the checker:
- Confirm that `opposed r` is a pair of points at Euclidean separation r. `border` uses `width (shot s) = s` and `axis_shape`.
- The statement concerns the *selected* phase only. The README's "the selected phase" (line 12) agrees, but line 14 does not say which phase.

**(ii) Vacuous or trivially satisfied hypotheses.** `outside` is stated for every `F : Final C f S`, given `Gallery C f`.
- `Gallery.lead` quantifies over every `S`, `Seed` and `Spec.Algebra` with `Locals`. For each it asks for a `Scribe`. `Scribe` asserts:
  - `BQ Z V → ∞`;
  - `LogZoom/BQ → 1/slopeConstant`;
  - the `gallery` and `goal` limits toward `(4·d2 G)•OScale`.
- These are convergence statements about the lattice blocking, so `Gallery` is not trivially true.
- `Scribe.goal` quantifies over *every* `T : Table C.book`. The second pass found this is genuine and cheap:
  - `Store_l` proves `goal` from `july … T` (Chart/Time.lean:64–65).
  - `july` uses `center_plus` (Chart/Nectar.lean:56): `stressTrace (reCenter S X.energy) = theta T X.energy + c • S.unit 4`. The left side does not depend on T, so T changes only the scalar `c`.
  - `shift_unit` (Nectar.lean:69) shows the `c • unit` term vanishes under the zoom.
  - So the limit is the same for every T, and `tagline` uses only `goal (selected F)`.
- `gang` *proves* `Gallery` from its inputs, so `Gallery` is inhabited if those inputs are. The question becomes whether `Sceptre`, `Grant` and the others at Bardo.lean:78–81 are discharged from the run without circularity. Section 4 traces this to `constructionRun`.

**(iii) Where the content comes from.**
- The *value* of the constant is fixed by definitions: `award`, `d2` and `b0` are written down in terms of `slopeConstant`. The proof in `tagline` (Day.lean:50) combines `Scribe.goal` (via `rainbow`) with the free Wick normalization `wick_norm` and `beta_eq`.
- So the asymptotic asserts that the rescaled trace two-point function converges to the free-field Wick value times (4·d2)², and that the log-zoom/BQ clock converges to 1/slopeConstant. Both limits come from `Scribe`. `gang` derives `Scribe` (via `Store_l` and `july`) from the run's hypotheses, including `Sceptre` and `Grant` (per-scale bounds on the run's RG flow) and also `Scrim`, `supportQ`, `Moonlit`, `auraQ`, `Marvel` and `CellHyp` (Chart/Time.lean:12–33, 60–68).
- The transfer from the table to the selected phase uses the phase certificate: `rainbow ... R H'.still H'.states H'.chosen F.α.atPoint` in `tagline`, with `R := F.phase.phase.decomposition`. That links this component to Dossier 2.
- Our preliminary reading: the constant and the limits come from lattice and RG data and a free-field normalization; `Final` does not supply them. The transfer to the selected phase does use `Final`'s phase certificate (`F.phase.phase`, Day.lean:51–53).
- To be confirmed by the checker: (a) that `Sceptre` and `Grant` are about the run's actual RG representatives (`C.path.rep`), not about free parameters; (b) that nothing in `Final` supplies the constant directly.
