# Row 13: where the trace asymptotic gets its content

Source: yang-mills-group/OpenAI-YM-20261028 at commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464. This note is a reading of the code, not a computation. Dossier 1 carries the definitions it uses.

## The chain from `hR` back to `Gallery`

1. `YM/R2I/Campaign/Accepted.lean:153–154`:
   `have hR (f) (S) (F:Spec.Final R.family f S) : Trace.Target.Result F h := Trace.Target.assembled F h (Trace.arenaT F h (Trace.crest_ready F h (H.gallery f)))`.
   This matches the handoff's description of line 153.
2. `YM/TraceExtension/Belfry.lean:31`, `crest_ready`. It applies `Verse.outside F h hx` (`Cape.lean:77`) to get `Crest.at_length : EuclideanAsymptotic F (award G)`.
3. `H.gallery f`, from `Funded.gallery` (`Accepted.lean:93–95`). It projects the 8th component of `h.attentive ...`, which is `Attentive` (`YM/R2I/Campaign/Clock.lean:40`). That carries `∀ f, CompleteWeak Z f ∧ Trace.Over.Gallery Z f` for the family `Z := Family.mk (Issue.trail T) (hol G) (Labels.frames G) (localSection G) t S`.
4. The `Gallery` conjunct is proved at `YM/Integration/RG05Preconstruction/Bardo.lean:81` (`plentifulWithPrediction`) by
   `Trace.Over.gang hM hG hS0 hq hS htF hΓ hL hT hS.costs.night (…Q i ≥ 2…) (hV1 |> Trace.Margin.honor _) S' _ _ ht' hU`.
   Its inputs are built in lines 72–80:
   - `htF : Trace.Terrace.Sceptre C K'` comes from `Quince.attain b T'' hX.nest hG hExt.tracing hNe hM` (line 78).
   - `hT`, a `Trace.Margin.Grant`, comes from `Trace.Margin.agenda` on an ultrafilter `L ≤ F.fuse` (lines 79–80).
   - `hΓ : supportQ` comes from the support exponent ≥ 100 (lines 72–73).
5. `gang` (`TraceExtension/Chart/Line.lean:49`) builds each `Scribe` with `Store_l` (`Chart/Time.lean:63`).
   - `Scribe.goal` and `Scribe.gallery` come from `july ... T` and `leaderB`.
   - `Scribe.clock` comes from `zoom_BQ`.
6. `Funded` for the headline: `YM/Independent/ConstructionRun.lean:14` (`constructionRun`), via `selectRunWithTreasuryPeriod_preselected_quote_orders_postnumeric`.

## Reading

- The asymptotic's *value* is fixed by definitions: `award`, `d2` and `b0` are written in terms of `Gauge.slopeConstant`, and they give 3·lieDim/π⁴.
- Its *truth* for the constructed field rests on `Scribe`: convergence of the zoomed, centered stress trace to `(4·d2 G)•OScale`, and of the clock `LogZoom/BQ` to `1/slopeConstant`.
- `gang` derives `Scribe` from the run's hypotheses, including `Sceptre` and `Grant`. These are per-scale bounds stated on the run's own RG representatives (`C.path.rep`, `C.path.levels`), together with free Wick normalization (`wick_norm`) and `beta_eq` in `tagline`.
- On this reading, the content comes from lattice and RG data of the run, not from structure carried in `Final`.
- One qualification: the step from the table to the *selected phase* goes through the phase certificate (`tagline` uses `F.phase.phase.decomposition`, `.still`, `.states`, `.chosen`; see Dossier 2).

What this reading does not settle:
- Whether `Sceptre` and `Grant` are themselves proved from estimates, or reduce to choices made in `Funded`/`Attentive`. Next step: follow `Quince.attain` and `Trace.Margin.agenda`.
- `Scribe.goal`'s quantification over every `T` is genuine but cheap: T changes only a multiple of the unit, which vanishes under the zoom (`center_plus` and `shift_unit`, Chart/Nectar.lean:56, 69; see Dossier 1).
