# eta/s gate Session 2, second test (plan registered before this is run): R6-NLO under a correlation-agnostic data region
# (Bonferroni box) at 1.5 T_c, and the NLO-pinned probe at 1.9 and 2.25 T_c (Ding-Shu-Zhang data). Floating point.
# Band: NLO scale variation with phi_T^eta numerical, extracted from Altenkort et al.'s no-anomalous NLO fit (Spf_fitted.dat);
# phi depends on omega/T only. Coupling at temperature T: g^2(mu_opt(1.5 T_c)) = 2.2346 run (4-loop) to mu in units of 1.5 T_c.
import os, numpy as np, cvxpy as cp
from scipy.integrate import quad
from scipy.stats import norm
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, 'nlo_band.py')).read().split('print(')[0])          # g2 (mu in units of T at 1.5 T_c), muopt
P = np.loadtxt(os.path.join(HERE, 'phi_num_from_altenkort.csv'), delimiter=',', skiprows=1); wp, ph = P[:, 0], P[:, 1]
dA = 8
def fint(x): return quad(lambda s: s**4*np.cosh(x*s)**2/np.sinh(s)**2, 0, 60, limit=200)[0]
def load(path):
    d = np.loadtxt(path, comments='#'); tau = d[:, 0]
    Gn = np.array([32*dA/(5*np.pi**2)*(fint(1-2*t) - np.pi**4/72) for t in tau])
    return dict(tau=tau, G=d[:, 1]*Gn, S=d[:, 2]*Gn)
DD = os.path.join(HERE, 'data')  # DSZ files: viscosity_data_v2/data/<T>/<T>_Corr_Shear_Flow_Extrap_Separ_25_1.dat
SETS = {('altenkort', 1.5): load(os.path.join(DD, 'altenkort_final_UU.dat')),
        ('dsz', 1.5): load(os.path.join(DD, 'dsz_1_5Tc.dat')),
        ('dsz', 1.9): load(os.path.join(DD, 'dsz_1_9Tc.dat')),
        ('dsz', 2.25): load(os.path.join(DD, 'dsz_2_25Tc.dat'))}
def wK(w, t):
    w = np.asarray(w, float); out = np.full(w.shape, 2.0); m = w > 1e-12
    out[m] = w[m]*np.cosh(w[m]*(0.5-t))/np.sinh(w[m]/2); return out
nodes = [0.0]; h = 0.01
while nodes[-1] < 120.0:
    nodes.append(nodes[-1]+h); h = min(h*1.03, 0.5)
nodes = np.array(sorted(set([round(x, 10) for x in nodes]) | {5.0, 10.0, 20.0})); n = len(nodes); dn = np.diff(nodes)
def Wmat(tau):
    xg, wg = np.polynomial.legendre.leggauss(12); W = np.zeros((len(tau), n))
    for k in range(n-1):
        a, b_ = nodes[k], nodes[k+1]; x = (a+b_)/2+(b_-a)/2*xg; ww = wg*(b_-a)/2; l = (b_-x)/(b_-a); r = (x-a)/(b_-a)
        for i, t in enumerate(tau):
            v = wK(x, t)*ww; W[i, k] += v@l; W[i, k+1] += v@r
    return W/np.pi
fl = dA/(160*np.pi)*np.where(nodes > 1e-8, nodes**3/np.tanh(np.maximum(nodes, 1e-8)/4), 4*nodes**2)
WM = {k: Wmat(v['tau']) for k, v in SETS.items()}
def band_T(w, TT):  # TT = T/T_c; mu in units of this T, converted to units of T(1.5 T_c) for g2
    w = np.asarray(w, float); p = np.interp(w, wp, ph); muref = np.maximum(muopt, w); s = TT/1.5
    mus = [0.5*muref, muref, 2*muref, 0.5*muopt+0*w, 2*muopt+0*w]
    V = np.array([1-10*g2(m*s)*3/(16*np.pi**2)*(2/9+p) for m in mus]); return V.min(0), V.max(0)
def solve(key, region, w0=10.0, s_hi=0.01, s_lo=0.1, free_ir=False):
    d = SETS[key]; Ws = WM[key]/d['S'][:, None]; Gs = d['G']/d['S']; m = len(Gs)
    blo, bhi = band_T(np.maximum(nodes, w0), key[1]); up = nodes >= w0
    slope = np.where(nodes[:-1] >= w0, s_hi, s_lo)*dn; rows = up[:-1] if free_ir else np.ones(n-1, bool)
    out = []
    for sense in ('min', 'max'):
        D = cp.Variable(n, nonneg=True); lam = cp.Variable(n, nonneg=True); r = Ws@(D+cp.multiply(fl, lam)) - Gs
        cons = [D[1:] <= D[:-1], cp.abs(lam[1:]-lam[:-1])[rows] <= slope[rows], lam[up] >= blo[up], lam[up] <= bhi[up]]
        if not free_ir: cons.append(lam[~up] <= 2)
        if region == 'chi2': cons.append(cp.sum_squares(r) <= {11: 19.675, 12: 21.026, 7: 14.067, 6: 12.592}[m])
        else: cons.append(cp.abs(r) <= norm.ppf(1-0.05/(2*m)))   # Bonferroni box, 95% familywise
        p = cp.Problem(cp.Minimize(D[0]) if sense == 'min' else cp.Maximize(D[0]), cons); p.solve(solver='CLARABEL')
        out.append(round(float(p.value), 4) if p.status == 'optimal' else p.status)
    st = out[0]
    out.append('PASS-level' if isinstance(st, float) and st >= 1e-3 else 'FAIL-level' if isinstance(st, float) else 'INFEASIBLE' if st == 'infeasible' else 'undecided (' + str(st) + ')')
    return out
if __name__ == '__main__':
    print("nodes", n, "| Bonferroni z for 11, 12, 7, 6 points:", [round(norm.ppf(1-0.05/(2*m)), 4) for m in (11, 12, 7, 6)])
    print("PRIMARY  Altenkort 1.5 T_c, R6-NLO, Bonferroni box:", solve(('altenkort', 1.5), 'box'))
    for key in SETS:
        for region in ('box', 'chi2'):
            for fi in (False, True):
                print(f"{key[0]:9s} {key[1]:4} T_c  {region:4s} {'no caps below w0' if fi else 'main class      '}:", solve(key, region, free_ir=fi), flush=True)
