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
