# Backtracking enumeration of all permutations of 16 points preserving given families of blocks
# (each family mapped onto itself). Blocks as bitmasks.
def block_perms(families):
    fams = [list(f) for f in families]
    fsets = [set(f) for f in fams]
    out = []
    pi = [-1] * 16
    used = 0
    def ok(k):
        D = (1 << (k + 1)) - 1
        imgD = 0
        for i in range(k + 1): imgD |= 1 << pi[i]
        for F, Fs in zip(fams, fsets):
            for B in F:
                inn = B & D; outn = D & ~B
                im_in = 0; im_out = 0
                for i in range(k + 1):
                    if inn >> i & 1: im_in |= 1 << pi[i]
                    elif outn >> i & 1: im_out |= 1 << pi[i]
                if not any((C & im_in) == im_in and (C & im_out) == 0 for C in F):
                    return False
        return True
    def rec(k, used):
        if k == 16:
            # final check: exact family preservation
            for F, Fs in zip(fams, fsets):
                for B in F:
                    im = 0
                    for i in range(16):
                        if B >> i & 1: im |= 1 << pi[i]
                    if im not in Fs: return
            out.append(tuple(pi)); return
        for j in range(16):
            if used >> j & 1: continue
            pi[k] = j
            if ok(k): rec(k + 1, used | (1 << j))
            pi[k] = -1
    rec(0, 0)
    return out
