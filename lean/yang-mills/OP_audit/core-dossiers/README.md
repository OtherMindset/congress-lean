# Core dossiers: cross-family checks of OpenAI's Yang–Mills construction (rubric row 9)

These are self-contained dossiers for the three load-bearing components of yang-mills-group/OpenAI-YM-20261028 at commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464. Each is at most 12,000 characters. They are meant for checkers at the Long Table yang-mills table.

| File | Component | Main statement |
|---|---|---|
| D1_trace_asymptotic.md | Trace asymptotic | `YM.Trace.Verse.outside` (Verse/Cape.lean:77), `Gallery` (Chart/Line.lean:41), `gang` (:49) |
| D2_phase_decomposition.md | Phase decomposition | `YM.EveryPhase.all_characters` (EveryPhase/Extension.lean:75), `Resolution.barycenter` (Phase/Mixture.lean:113) |
| D3_continuum_extraction.md | Continuum extraction | `Run.extractible17` (RG17/Joint.lean:61), `jewelOf17` (:102) |
| R13_hR_trace.md | Row 13 | `hR` (R2I/Campaign/Accepted.lean:153) traced back to `Gallery` |
| row8_axioms.lean | Row 8 | `#print axioms` script for the build. Its output is added when run. |

Each dossier asks the same three questions of its component:
- (i) Does the Lean statement say what the README says?
- (ii) Is any hypothesis vacuous or trivially satisfied?
- (iii) Where does the component's content come from?

Method:
- Statements and definitions were read from the source at the pinned commit.
- Headline reachability was taken from the repository's own `verification/declaration-usage.tsv`.
- Proofs are omitted.
- A mechanical pass checked every quoted line against the source.
- A second pass by a separate Opus 5.5 reader checked citations, closure and scope.

Licence: the quoted Lean is Apache-2.0. Upstream LICENSE and NOTICE are kept as UPSTREAM-LICENSE and UPSTREAM-NOTICE.
