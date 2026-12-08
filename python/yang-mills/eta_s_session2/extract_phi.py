# Extract the numerical phi_T^eta (Zhu-Vuorinen / Vuorinen-Zhu) from Altenkort et al.'s no-anomalous NLO fit.
# Usage: python3 extract_phi.py <path to Dataset_Viscosity>   (archive doi:10.4119/unibi/2980224)
# Spf_fitted.dat = A + B rho_NLO, rho_NLO in the printed eq. (24) normalisation; lambda = rho_NLO/rho_LO;
# phi = (1 - lambda)/(10 c) - 2/9 with c = g^2(max(mu_opt, omega)) N/(16 pi^2), g^2 as in nlo_band.py.
import os, sys, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, 'nlo_band.py')).read().split('print(')[0])
base = os.path.join(sys.argv[1], 'data', 'UU_spf', 'no_anomalous', 'NLO', 'model1')
S = np.loadtxt(os.path.join(base, 'Spf_fitted.dat')); A, B = np.loadtxt(os.path.join(base, 'params_fitted.dat'))[:2, 0]
w = S[:, 0]; lam = (S[:, 1]/w - A)/(B*8/(10*np.pi)*w**3/np.tanh(w/4))
m = (w >= 3.2) & (w <= 200)
phi = (1-lam[m])/(10*g2(np.maximum(muopt, w[m]))*3/(16*np.pi**2)) - 2/9
np.savetxt(os.path.join(HERE, 'phi_num_from_altenkort.csv'), np.column_stack([w[m], phi]), delimiter=',',
           header='w_over_T,phi_T_eta (extracted from Altenkort no_anomalous NLO model1 Spf_fitted, g2 running as nlo_band.py)', comments='')
for x in (5, 7, 10, 12, 15, 20):
    i = np.argmin(abs(w[m]-x)); print(f"omega = {w[m][i]:.3f} T: lambda = {lam[m][i]:.4f}, phi = {phi[i]:+.5f}")
