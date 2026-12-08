# Dossier 3: continuum extraction

Source: yang-mills-group/OpenAI-YM-20261028 at commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464 (Apache-2.0; its LICENSE and NOTICE are copied here as UPSTREAM-LICENSE and UPSTREAM-NOTICE). All paths are relative to that repository. Lean excerpts are verbatim, with two exceptions: where a structure is shown on one line, its fields are joined with `;`, and `...` marks omitted binders. Proofs are omitted.

## 1. OpenAI's claim (README.md)

- Line 11: "Separated test-function moments have the full mesh limit at suitable fixed volumes, then the asserted volume limit."
- Line 20: "It chooses the family once, then refines each requested mesh/volume order."

## 2. Lean statements (`YM/RG17/Joint.lean`)

`:61`
```lean
theorem Run.extractible17 (R:Run G) (hG:G.Simple)
    (L:OPE.Package R.family R.w (mutt R.family.path.levels R.Q) R.doors)
    (f:Extraction.Order) : ∃ (g:Extraction.Order) (S:Table R.family.book)
      (F:Spec.Final R.family (f.refine g) S) (X:Climb.Scaling S),
      OPE.Services R.family (f.refine g) S ∧ Pert.FirstExtension F X
```
`:102`
```lean
theorem jewelOf17 (T:Campaign R) (W:Pillars R T) (h:G.Simple) (hC:Locrian R) (hJ:Jams.Wild R.kit.shape R.alloy.delay)
    (v:ℕ→ℕ→ℝ) (Θ:Luna.Tableau T.width 300) (hk:Campaign.Sky R T Θ v) : Jewel R T W
```
Both are reached by headlines (`verification/declaration-usage.tsv`). `YM.RG17.supplies` (`:125`), in the same file, is marked **outside**: no headline reaches it. The headline instead repeats its steps in `YM/R2I/Campaign/Accepted.lean:150` (`fromFunded`).

## 3. Definitions closure (statement level)

The extraction order, `YM/Extraction/Orders.lean`:
- `:34` `structure Order where mesh : Sequence; per : Sequence`
- `:40` `def refine (f g : Order) := Order.mk (f.mesh.after g.mesh) (f.per.after g.per)`
- `:61`
  ```lean
  def limits (f : Order) (A : ℕ → Prop) (W : ℕ → ℕ → X) (x : X) := (∀ᶠ k : ℕ in atTop, A (f.per k)) ∧
    ∃ v : ℕ → X,
      (∀ p, A p → Tendsto (fun j => W (f.mesh j) p) atTop (𝓝 (v p))) ∧
      Tendsto (fun k => v (f.per k)) atTop (𝓝 x)
  ```

The lattice-to-table link, `YM/Extraction/Limits.lean`:
- `:26`
  ```lean
  def smears (N p : ℕ) {n : ℕ} (v : Fin n → C.book.Token) (t : Test n) :=
    (C.S.a N : ℂ)^(4*n) * ∑ r : Fin n → Site (C.side N p), t (cells C N p r) * C.numeric N p v r
  ```
- `:32`
  ```lean
  structure Ordered : Prop where
    reads (n : ℕ) (v : Fin n → C.book.Token) (t : Test n) :
      f.limits (fun p => suitable C.S p t) (fun N p => smears C N p v t)
        (t.applyTo (fun x => S.read x v))
  ```
- `:57` `structure Meshes (P : ℕ → Table C.book)`, with fields `continuous` and `onK` (lattice `C.numeric` → `(P p).read`, uniformly on compacts inside `Cyclic C.S p n`).
- `:64` `def VolumePoints (P : ℕ → Table C.book) := ∀ n K, IsCompact K → K ⊆ generic n → ∀ v ε, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ K, ‖(P (f.per i)).read x v - S.read x v‖ < ε`. This is abridged here, with the binder types omitted; the verbatim text is at the line cited.
- `:68` `def PointLimits := ∃ P : ℕ → Table C.book, f.Meshes C P ∧ f.VolumePoints C S P`
- `YM/Extraction/Patch.lean:31` `def suitable (p : ℕ) (f : Test n) := tsupport f ⊆ Inside S p n`

The container, `YM/Spec/Closed.lean`:
- `:20`
  ```lean
  structure Seed (C : Family G) (f : Order) (S : Table C.book) : Prop where
    cutoff : C.Makes
    ordered : f.Ordered C S
    generic : f.PointLimits C S
    kernel : S.Hierarchy
    copies : CellHyp C f
    corrected : RankWidths C f S
  ```
- `:58` `def Calibrated (C : Family G) : Prop := ∃ (S : Sheet G) ... (F : ℕ → ∀ p, Trail B.a p), B.bake.Stays F ∧ C.path=B.bake.make F ∧ ∀ N m p, m<N → B.Move N m p (F N p m) (F N p (m+1))`. This is abridged; the binder list is at the line cited.
- `:64` `Final`, with fields `calibration`, `room : Seed`, `sector`, `α`, `phase`, `B`, `A`, `action` and `realization` (listed in full in Dossier 1).

The conclusions:
- `YM/OPE/Exchange/Arrangement.lean:56` `structure Services ... where schedule : Org.Grill C F; simpleGate : G.Simple; purchase : ∃ W r D, Package C W r D; along : ∃ M V E H, Base C F M V E S H`
- `YM/Pert/FirstTarget.lean:26` `structure FirstExtension ... (b : Final C f S) (X : Scaling S) : Prop`, with fields:
  - `fit`;
  - `jets`, the rescaled physical correlators' derivatives converging to the free ones with stress, on compacts in `conf n`;
  - `ranks`, where `finrank (ker currentDiv) = 1`;
  - `derivatives`;
  - `rotations`.
- `YM/FullVolume/Finale/Program.lean:133` `structure Jewel (R : Run G) (T : Campaign R) (W : Pillars R T)`. Its continuum-relevant fields:
  ```lean
    actual : R.family.Makes
    sampler : ∀ f : Extraction.Order, ∃ (g : Extraction.Order) (S : Table R.family.book),
      Nonempty (Spec.Final R.family (f.refine g) S) ∧
      (Extraction.Order.mk Extraction.Sequence.full (f.refine g).per).Ordered R.family S
    fullMesh : PositionsUV R.family Extraction.Sequence.full
  ```
  Its other fields are `shape`, `primary`, `acquires`, `curves`, `unique`, `tuning`, `costs`, `deployed` and `serves`.

Not expanded here: `Sequence` and `after`, `Sequence.full` (`Orders.lean:27`, `⟨id, …⟩`: the full mesh), `Climb.Scaling`, `mutt`, `Jams.Wild`, `Luna.Tableau`, `Org.Grill`, `Base`, `Test n`, `Inside`, `Campaign` (`YM/FullVolume/Stage/Crests.lean:20`), `Run` (`YM/FullVolume/Cross.lean:30`), `Pillars` (`YM/FullVolume/Gables/Vendee.lean:22`), `OPE.Package` (`YM/OPE/Replicas/Budget.lean:13`), `Locrian` (`YM/FullVolume/Roll/Meridian.lean:19`), `Campaign.Sky` (`YM/FullVolume/Fares/Oz.lean:22`), `C.numeric`, `CellHyp`, `RankWidths`, `S.Hierarchy` and `PositionsUV`.

## 4. Hypotheses and where they are discharged

`extractible17`:
- `R`, `hG` and `f` are universally quantified.
- `L : OPE.Package ...` is discharged at `Accepted.lean:157` by `he.toPackage`, where `he := H.logPackage W h` (line 152; `Funded.logPackage`, line 100).
- Inside the proof, the `Final` comes from `Pert.withFinal` (Joint.lean:88; `YM/Pert/Construction.lean:21`). Its `Seed` is the `s` obtained from `R.bought ... hT.reception` (Joint.lean:66–71).

`jewelOf17`:
- `hC : Locrian R`, `hJ : Jams.Wild ...` and `hk : Campaign.Sky ...` are the `Funded` fields `locrian`, `wild` and `hasSky` (Accepted.lean:64, 65, 73), applied at `Accepted.lean:89–91` (`Funded.jewel`).
- `Funded` for the headline is produced by `YM/Independent/ConstructionRun.lean:14` (`constructionRun`). Its `EventuallyPaid` argument there is instantiated with `fun _ => True` (lines 18–19).
- `sampler` combines two parts (Joint.lean:110–111). `R.again` (`YM/FullVolume/Cross.lean:73`) gives `Nonempty (Spec.Final ...)` for each order. The full-mesh `Ordered` comes from `from_spec` (`YM/FullVolume/Finale/Program.lean:117`) using `PositionsUV` (`hP := realUV …`, Joint.lean:105).

None of the three hypotheses is carried at the headline.

## 5. The three questions for this component

**(i) Statement drift.**
- "Full mesh limit at suitable fixed volumes, then the asserted volume limit" matches `limits`:
  - for every volume index `p` with `suitable` (test support inside `Inside S p n`), the mesh limit `j → ∞` of `smears` exists;
  - the volume limit along `f.per` then converges to `∫ t · S.read`.
- "Chooses the family once, then refines each requested order" matches `∀ f, ∃ g` with `f.refine g`.
- `Jewel.sampler` asserts `Ordered` for `Order.mk Sequence.full (f.refine g).per`: the *full* mesh sequence at the refined volumes. That is stronger than the requested order and matches "full mesh limit".
- We find no drift in these two sentences. Note that `Ordered` concerns smeared moments, and pointwise convergence is in `PointLimits` at `generic` points only.

**(ii) Vacuous or trivially satisfied hypotheses.**
- `limits` is not vacuous. It demands `∀ᶠ k, A (f.per k)`, and the volume limit is required to exist.
- `suitable` excludes tests near the seam of a small volume.
- `Ordered.reads` asserts `limits` for every test `t`, and `limits` contains `∀ᶠ k, suitable (f.per k) t`. So, as a consequence of `Ordered`, every test is eventually suitable along the volume order. This is not shown separately.
- `constructionRun` instantiates `EventuallyPaid` with `True`, which is harmless (it removes a constraint).
- The usage table marks `RG17.supplies` as outside the headlines. Any post should cite `extractible17`, `jewelOf17` and `fromFunded`, not `supplies`.

**(iii) Where the content comes from.**
- The table `S` is tied to the Wilson family through `smears`, which is built from `C.numeric`, the lattice moments of the family `C`.
- `C` in turn is tied to the RG flow through `Calibrated` (`C.path = B.bake.make F`).
- So the continuum extraction's content is lattice data along an RG-built path, carried by `Seed` and `Calibrated` inside `Final`. These are Props that must be proved when `Final` is built (`withFinal`, `R.again`); they are not assumed.
- To be confirmed by the checker: that `C.numeric` is the Wilson moment the README describes (`WilsonBridge.lean:49`, `moment_eq`, and `:57`, `smear_eq`, relate it to the public `wilsonFamily`), and that `R.again`'s `ahead` (`YM/FullVolume/Forge.lean:60`) does not obtain `Ordered` from a compactness choice with no lattice input.
