# Registered variant v3 (omega0 = 5 T) of plan #mxekfr2e-zr5g8r, with the NLO band built from the numerical phi_T^eta
# extracted from Altenkort et al.'s no-anomalous NLO fit (Spf_fitted.dat / params_fitted.dat, model1), and a post-hoc rerun
# of the main class (omega0 = 10 T) with that band. Floating point (cvxpy/Clarabel).
import os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'probe_r6nlo.py')).read().split("if __name__ == '__main__':")[0]
exec(src)
P = np.loadtxt(os.path.join(HERE, 'phi_num_from_altenkort.csv'), delimiter=',', skiprows=1); wp, ph = P[:, 0], P[:, 1]
cA = lambda mu: g2(mu)*3/(16*np.pi**2)
def band_num(w):
    w = np.asarray(w, float); p = np.interp(w, wp, ph); muref = np.maximum(muopt, w)
    mus = [0.5*muref, muref, 2*muref, 0.5*muopt+0*w, 2*muopt+0*w]
    V = np.array([1-10*cA(m)*(2/9+p) for m in mus]); return V.min(0), V.max(0)
lo5, hi5 = band_num(np.maximum(nodes, 5.0))
globals()['blo'], globals()['bhi'] = lo5, hi5
print("v3 omega0=5 T, numerical-phi band, |lambda'|<=0.04/T above 5 T:", solve(w0=5.0, s_hi=0.04))
print("post-hoc: main (omega0=10 T) with numerical-phi band, |lambda'|<=0.01/T:", solve(w0=10.0))
print("post-hoc: v7-type (omega0=10, no caps below) with numerical-phi band:", solve(w0=10.0, free_ir=True))
