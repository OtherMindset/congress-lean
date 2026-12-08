# Step D probe, eta/s gate Session 2: class R6-NLO and its pre-registered robustness variants.
# f = D + lambda f_LO (+ optional tau-independent constant c in G), D >= 0 non-increasing, eta/T^3 = D(0).
# omega >= w0: lambda in the NLO band (scaled about its midpoint by `bscale`), |lambda'| <= s_hi;
# omega <  w0: 0 <= lambda <= 2, |lambda'| <= s_lo.  Diagonal chi^2 region.  Floating point (cvxpy/Clarabel).
import numpy as np, sys, cvxpy as cp
from scipy.integrate import quad
import os; HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, 'nlo_band.py')).read().split('print(')[0])  # band(), g2(), no printing
dA = 8
def fint(x): return quad(lambda s: s**4*np.cosh(x*s)**2/np.sinh(s)**2, 0, 60, limit=200)[0]
def load(path, chi2max):
    d = np.loadtxt(path, comments='#')
    tau = d[:, 0]; Gn = np.array([32*dA/(5*np.pi**2)*(fint(1-2*t) - np.pi**4/72) for t in tau])
    return dict(tau=tau, G=d[:, 1]*Gn, S=d[:, 2]*Gn, CH=chi2max)
DATA = {'altenkort': load(os.path.join(HERE, 'data', 'altenkort_final_UU.dat'), 19.675),
        'dsz': load(os.path.join(HERE, 'data', 'dsz_1_5Tc.dat'), 21.026)}
def wK(w, t):
    w = np.asarray(w, float); out = np.full(w.shape, 2.0); m = w > 1e-12
    out[m] = w[m]*np.cosh(w[m]*(0.5-t))/np.sinh(w[m]/2); return out
def grid(h0=0.01, Om=120.0):
    nodes = [0.0]; h = h0
    while nodes[-1] < Om:
        nodes.append(nodes[-1]+h); h = min(h*1.03, 0.5)
    return np.array(sorted(set([round(x, 10) for x in nodes]) | {5.0, 10.0, 20.0}))
def Wmat(nodes, tau):
    xg, wg = np.polynomial.legendre.leggauss(12); W = np.zeros((len(tau), len(nodes)))
    for k in range(len(nodes)-1):
        a, b_ = nodes[k], nodes[k+1]; x = (a+b_)/2+(b_-a)/2*xg; ww = wg*(b_-a)/2
        l = (b_-x)/(b_-a); r = (x-a)/(b_-a)
        for i, t in enumerate(tau):
            v = wK(x, t)*ww; W[i, k] += v@l; W[i, k+1] += v@r
    return W/np.pi
fLO = lambda w: dA/(160*np.pi)*np.where(w > 1e-8, w**3/np.tanh(np.maximum(w, 1e-8)/4), 4*w**2)
nodes = grid(); n = len(nodes); dn = np.diff(nodes); fl = fLO(nodes)
WM = {k: Wmat(nodes, v['tau']) for k, v in DATA.items()}
blo, bhi, _ = band(np.maximum(nodes, 10.0))
def solve(data='altenkort', w0=10.0, bscale=1.0, s_hi=0.01, s_lo=0.1, contact=False, free_ir=False):
    d = DATA[data]; Ws = WM[data]/d['S'][:, None]; Gs = d['G']/d['S']
    up = nodes >= w0; mid = (blo+bhi)/2; hw = (bhi-blo)/2*bscale
    slope = np.where(nodes[:-1] >= w0, s_hi, s_lo)*dn
    hi_ok = nodes[:-1] >= w0  # slope rows enforced (all rows unless free_ir)
    out = []
    for sense in ('min', 'max'):
        D = cp.Variable(n, nonneg=True); lam = cp.Variable(n, nonneg=True)
        model = Ws@(D+cp.multiply(fl, lam))
        if contact:
            c = cp.Variable(nonneg=True); model = model + c/d['S']  # contact constant c >= 0 (positivity of rho/omega)
        rows = hi_ok if free_ir else np.ones(n-1, bool)
        cons = [D[1:] <= D[:-1], cp.abs(lam[1:]-lam[:-1])[rows] <= slope[rows],
                (lam[~up] <= 2) if not free_ir else (lam[0] >= 0),
                lam[up] >= (mid-hw)[up], lam[up] <= (mid+hw)[up], cp.sum_squares(model-Gs) <= d['CH']]
        p = cp.Problem(cp.Minimize(D[0]) if sense == 'min' else cp.Maximize(D[0]), cons)
        p.solve(solver='CLARABEL')
        out.append(round(float(p.value), 4) if p.status == 'optimal' else p.status)
    out.append('PASS-level' if isinstance(out[0], float) and out[0] >= 1e-3 else 'not > 0')
    return out
if __name__ == '__main__':
    print("nodes", n, "| node at 5/10/20:", all(np.isin([5.0, 10.0, 20.0], nodes)))
    runs = [("main R6-NLO (Altenkort, w0=10)", {}),
            ("v1 band x1.5", dict(bscale=1.5)),
            ("v2 slopes x2", dict(s_hi=0.02, s_lo=0.2)),
            ("v4 w0=20", dict(w0=20.0)),
            ("v5 DSZ data", dict(data='dsz')),
            ("v6 contact constant c >= 0", dict(contact=True)),
            ("v7 below w0: lambda >= 0 only", dict(free_ir=True))]
    for lab, kw in runs:
        print(f"{lab:34s} [min, max] eta/T^3 = {solve(**kw)}", flush=True)
    print("v3 w0=5: not run (needs numerical phi_T^eta between 5 and 10 T)")
