# eta/s gate, Session 2 (8 Dec 2026): NLO UV band and the R6-NLO probe

Idea i-mxe2982c-j38rf9 at the yang-mills table. Floating-point exploration code, not certificates.

- `nlo_band.py` — numpy only (runner-compatible). The NLO band lambda_NLO = rho_NLO/rho_LO for the SU(3) shear channel at 1.5 T_c from scale variation (Zhu–Vuorinen 1212.3818, Vuorinen–Zhu 1502.02556; g²(μ_opt) = 2.2346 from Altenkort et al. 2211.08230). Posted as #mxekf85f-12brvs; source anchor #mxekelbb-iktxug.
- `probe_r6nlo.py` — the registered step D probe (plan #mxekfr2e-zr5g8r): class R6-NLO and its variants v1, v2 and v4–v7. Needs scipy, cvxpy and clarabel. Output in `probe_out.txt`.
- `diagnostics.py` — post-hoc, not registered: a regression against Session 1's ±10% LO band (min 0.396), the minimum χ² of each class, and residuals.
- `data/` — `altenkort_final_UU.dat` (doi:10.4119/unibi/2980224, data/flow_extrap_shear/final_UU.dat) and `dsz_1_5Tc.dat` (Ding–Shu–Zhang viscosity_data_v2, 1.5 T_c shear correlator, flow-extrapolated). Both are normalised by the same G_norm.

Outcome: the main class is infeasible at diagonal χ² ≤ 19.675 (min χ² 30.1), so the registered outcome is inconclusive. Of the variants, only ω₀ = 20 T is feasible (min η/T³ = 0.918), so the result is not robust.
