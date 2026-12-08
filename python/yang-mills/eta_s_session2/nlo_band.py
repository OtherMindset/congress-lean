# NLO UV band for the SU(3) shear spectral function at T = 1.5 T_c (eta/s gate, Session 2).
# Source: Zhu-Vuorinen arXiv:1212.3818v1 line 456 = Vuorinen-Zhu arXiv:1502.02556v1 line 494:
#   rho_eta/(4 d_A) = (omega^4/(4 pi)) (1 + 2 n(omega/2)) { -1/10 + g^2 N/(4 pi)^2 (2/9 + phi_T^eta(omega/T)) },
#   rho_eta = -16 rho_{12,12};  phi_T^eta -> 41 pi^6 T^6/(3 omega^6) as omega -> inf (both papers).
# Hence lambda_NLO := rho_NLO/rho_LO = 1 - 10 c (2/9 + phi),  c = g^2 N/(16 pi^2),
# with rho_LO = d_A omega^4 coth(omega/4T)/(160 pi) in the eq. (21) normalisation of arXiv:2211.08230v2.
# Coupling: g^2(mu_opt) = 2.2346 at 1.5 T_c, ln(mu_opt/(4 pi T)) = -gamma_E - 1/22 (2211.08230v2, line 797);
# run with the 4-loop pure-glue MSbar beta function (b0..b3 for N_f = 0), RK4 in ln mu.
# Scales: mu_ref = max(mu_opt, omega) (Altenkort et al.), varied x{1/2, 1, 2}; plus mu_opt x{1/2, 2} (Vuorinen-Zhu's variation).
# phi above 10 T: phi in [0, 2 * asymptotic] (an assumption: only the leading asymptotic term is known in closed form).
import numpy as np
N = 3
z3 = 1.2020569031595942
b = [11.0, 102.0, 2857.0 / 2, 149753.0 / 6 + 3564 * z3]
muopt = 4 * np.pi * np.exp(-0.5772156649015329 - 1.0 / 22)
a0 = 2.2346 / (16 * np.pi ** 2)
def beta(a): return -2 * sum(bi * a ** (i + 2) for i, bi in enumerate(b))  # da/dln(mu)
def run(L1, steps=4000):
    L0 = np.log(muopt); h = (L1 - L0) / steps; a = a0
    for _ in range(steps):
        k1 = beta(a); k2 = beta(a + h * k1 / 2); k3 = beta(a + h * k2 / 2); k4 = beta(a + h * k3)
        a += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return a
Lt = np.linspace(np.log(3.0), np.log(500.0), 1201)
at = np.array([run(L, 400) for L in Lt])
def g2(mu): return 16 * np.pi ** 2 * np.interp(np.log(mu), Lt, at)
phias = lambda w: 41 * np.pi ** 6 / (3 * w ** 6)
def band(w):
    w = np.asarray(w, float); muref = np.maximum(muopt, w)
    mus = [0.5 * muref, muref, 2 * muref, 0.5 * muopt + 0 * w, 2 * muopt + 0 * w]
    V = np.array([1 - 10 * g2(m) * N / (16 * np.pi ** 2) * (2.0 / 9 + k * phias(w)) for m in mus for k in (0, 1, 2)])
    cen = 1 - 10 * g2(muref) * N / (16 * np.pi ** 2) * (2.0 / 9 + phias(w))
    return V.min(0), V.max(0), cen
print("mu_opt/T = %.4f; g2 at mu_opt/2, mu_opt, 2 mu_opt: %.4f %.4f %.4f; g2(10T) = %.4f; g2(40T) = %.4f" % (muopt, g2(muopt / 2), g2(muopt), g2(2 * muopt), g2(10.0), g2(40.0)))
for w in (10.0, 20.0, 40.0):
    lo, hi, ce = band(w)
    print("omega/T = %4.0f: band [%.4f, %.4f], half-width %.4f, central (mu = mu_ref) %.4f" % (w, lo, hi, (hi - lo) / 2, ce))
wf = np.linspace(10, 120, 11001); lo, hi, ce = band(wf)
s = max(np.max(np.abs(np.gradient(v, wf))) for v in (lo, hi, ce))
print("over 10 <= omega/T <= 120: lambda in [%.4f, %.4f], max |dlambda/domega| = %.4f /T" % (lo.min(), hi.max(), s))
lo5, hi5, _ = band(5.0)
print("omega/T = 5 with the asymptotic phi: [%.3f, %.3f] (asymptotic form not usable below about 7 T)" % (lo5, hi5))
