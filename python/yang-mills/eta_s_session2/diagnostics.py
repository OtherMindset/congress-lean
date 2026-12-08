# Post-hoc diagnostics for the step D probe (not part of the registered plan). Needs scipy, cvxpy, clarabel.
import os, numpy as np, cvxpy as cp
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, 'probe_r6nlo.py')).read().split("if __name__ == '__main__':")[0])
def minchi(data='altenkort', w0=10.0, lo=None, hi=None, s_hi=0.01, s_lo=0.1, free_ir=False, contact=None):
    d = DATA[data]; Ws = WM[data]/d['S'][:, None]; Gs = d['G']/d['S']; up = nodes >= w0
    lo = blo if lo is None else lo; hi = bhi if hi is None else hi
    slope = np.where(nodes[:-1] >= w0, s_hi, s_lo)*dn; rows = (nodes[:-1] >= w0) if free_ir else np.ones(n-1, bool)
    D = cp.Variable(n, nonneg=True); lam = cp.Variable(n, nonneg=True); model = Ws@(D+cp.multiply(fl, lam))
    if contact is not None:
        c = cp.Variable(nonneg=(contact == 'pos')); model = model + c/d['S']
    cons = [D[1:] <= D[:-1], cp.abs(lam[1:]-lam[:-1])[rows] <= slope[rows], lam[up] >= lo[up], lam[up] <= hi[up]]
    if not free_ir: cons.append(lam[~up] <= 2)
    p = cp.Problem(cp.Minimize(cp.sum_squares(model-Gs)), cons); p.solve(solver='CLARABEL')
    return round(p.value, 2), np.round(model.value-Gs, 2)
one = np.ones(n)
print("regression: Session 1 LO band 0.9..1.1, slope 0.1 everywhere, min chi2:", minchi(lo=0.9*one, hi=1.1*one, s_hi=0.1)[0])
for lab, kw in [("main", {}), ("v6 contact c>=0", dict(contact='pos')), ("contact either sign", dict(contact='free')),
                ("v7 free IR", dict(free_ir=True)), ("v5 DSZ", dict(data='dsz')), ("v5 DSZ + v7", dict(data='dsz', free_ir=True)),
                ("v4 w0=20", dict(w0=20.0))]:
    chi, pull = minchi(**kw); print(f"{lab:22s} min chi2 {chi}; pulls {pull}")
# Regression: Session 1's class (band 0.9-1.1 at omega >= 10 T, 0 <= lambda <= 2 below, |lambda'| <= 0.1/T everywhere).
d = DATA['altenkort']; Ws = WM['altenkort']/d['S'][:, None]; Gs = d['G']/d['S']; up = nodes >= 10
D = cp.Variable(n, nonneg=True); lam = cp.Variable(n, nonneg=True)
p = cp.Problem(cp.Minimize(D[0]), [D[1:] <= D[:-1], lam <= 2, cp.abs(lam[1:]-lam[:-1]) <= 0.1*dn, lam[up] >= 0.9, lam[up] <= 1.1,
                                   cp.sum_squares(Ws@(D+cp.multiply(fl, lam))-Gs) <= 19.675])
p.solve(solver='CLARABEL'); print("regression min eta/T^3 (Session 1 reported 0.396):", round(p.value, 4))
# lambda profile of the v4 (omega0 = 20 T) min-eta solution, against the NLO band
up = nodes >= 20; slope = np.where(nodes[:-1] >= 20, 0.01, 0.1)*dn
D = cp.Variable(n, nonneg=True); lam = cp.Variable(n, nonneg=True)
p = cp.Problem(cp.Minimize(D[0]), [D[1:] <= D[:-1], lam[~up] <= 2, cp.abs(lam[1:]-lam[:-1]) <= slope, lam[up] >= blo[up], lam[up] <= bhi[up],
                                   cp.sum_squares(Ws@(D+cp.multiply(fl, lam))-Gs) <= 19.675])
p.solve(solver='CLARABEL')
for x in (5, 10, 12.5, 15, 17.5, 20):
    i = np.argmin(abs(nodes-x)); print(f"v4 min-eta solution: lambda({nodes[i]:.1f} T) = {lam.value[i]:.3f}; NLO band there [{blo[i]:.3f}, {bhi[i]:.3f}]")
