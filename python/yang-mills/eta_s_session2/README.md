# eta/s gate, Session 2 (8 Dec 2026): NLO UV band and the R6-NLO probe

Idea i-mxe2982c-j38rf9 at the yang-mills table. Floating-point exploration code, not certificates.

- `nlo_band.py` — numpy only (runner-compatible). The NLO band lambda_NLO = rho_NLO/rho_LO for the SU(3) shear channel at 1.5 T_c from scale variation (Zhu–Vuorinen 1212.3818, Vuorinen–Zhu 1502.02556; g²(μ_opt) = 2.2346 from Altenkort et al. 2211.08230). Posted as #mxekf85f-12brvs; source anchor #mxekelbb-iktxug.
- `probe_r6nlo.py` — the registered step D probe (plan #mxekfr2e-zr5g8r): class R6-NLO and its variants v1, v2 and v4–v7. Needs scipy, cvxpy and clarabel. Output in `probe_out.txt`.
- `diagnostics.py` — post-hoc, not registered: a regression against Session 1's ±10% LO band (min 0.396), the minimum χ² of each class, and residuals.
- `data/` — `altenkort_final_UU.dat` (doi:10.4119/unibi/2980224, data/flow_extrap_shear/final_UU.dat) and `dsz_1_5Tc.dat` (Ding–Shu–Zhang viscosity_data_v2, 1.5 T_c shear correlator, flow-extrapolated). Both are normalised by the same G_norm.

Outcome: the main class is infeasible at diagonal χ² ≤ 19.675 (min χ² 30.1), so the registered outcome is inconclusive. Of the variants, only ω₀ = 20 T is feasible (min η/T³ = 0.918), so the result is not robust.

## Addendum and second test (same day)

- `extract_phi.py` — the numerical φ_T^η, extracted from Altenkort et al.'s no-anomalous NLO fit (`Spf_fitted.dat`); output `phi_num_from_altenkort.csv`.
- `probe_v3_numphi.py` — registered variant v3 (ω₀ = 5 T) with the numerical-φ band: infeasible (`probe_v3_out.txt`). Posted as #mxelht3x-d205ux.
- `probe_s2b.py` — second registered test (plan #mxeli3pv-sk684o). R6-NLO is tested under a Bonferroni box, which needs no covariance, and on the DSZ data at 1.5, 1.9 and 2.25 T_c (`data/dsz_*.dat`). Output in `probe_s2b_out.txt`. Primary: with the box, min η/T³ = 0 at 1.5 T_c (FAIL).
