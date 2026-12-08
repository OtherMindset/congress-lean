/-
Row 8 axiom audit for yang-mills-group/OpenAI-YM-20261028 at 3456e5e7.
Copy this file into the root of the Mac build (the folder with lakefile.toml) and run:

  lake env lean -j1 -DmaxHeartbeats=0 -DmaxRecDepth=4096 row8_axioms.lean > row8_axioms.out 2>&1

Expected: each line lists only [propext, Classical.choice, Quot.sound].
Any other axiom (including sorryAx) is a finding.

The four fields of Hierarchy.Properties at the witness are proved inside
YangMills.constructed (Construction.lean:36–37) by wilsonLimit, publicReconstruction,
publicOPE and publicTrace. Those bridges are printed separately below.
-/
import Solution
import Construction
import ConcreteSU2

-- headline
#print axioms YangMills.jointExistence
#print axioms YangMills.constructed
#print axioms YangMills.su2Theory

-- bridges: the four Hierarchy.Properties fields, then the rest
#print axioms YangMills.wilsonLimit
#print axioms YangMills.publicReconstruction
#print axioms YangMills.publicOPE
#print axioms YangMills.publicTrace
#print axioms YangMills.regular
#print axioms YangMills.fromWilson
#print axioms YangMills.view_axioms
#print axioms YangMills.contactDistribution

-- component 1: trace asymptotic
#print axioms YM.Trace.Verse.outside
#print axioms YM.Trace.Over.gang
#print axioms YM.Trace.crest_ready
#print axioms YM.PhysicalNext.Repeat.Legato.R2I.RG05Joint.plentifulWithPrediction

-- component 2: phase decomposition
#print axioms YM.EveryPhase.all_characters
#print axioms YM.OS.Spread.Resolution.barycenter
#print axioms YM.EveryPhase.barycenter
#print axioms YM.Pert.withFinal

-- component 3: continuum extraction
#print axioms YM.PhysicalNext.Repeat.Legato.Run.extractible17
#print axioms YM.FullVolume.Final.jewelOf17
#print axioms YM.PhysicalNext.Repeat.Legato.Run.again

-- the path through Funded used by the headline
#print axioms YM.R2IGoals.fromFunded
#print axioms YM.Independent.constructionRun
