# Collect all numbers into results.json (+ a couple of structural facts).
import json
from collections import Counter
OUT = '/home/claude/explore_count'
r1 = json.load(open(OUT + '/results_s1.json')); E = json.load(open(OUT + '/enum.json'))
lp = json.load(open(OUT + '/lp_sym.json')); O = json.load(open(OUT + '/orbits.json'))
G = json.load(open(OUT + '/G.json')); I = json.load(open(OUT + '/invariants.json'))
pc = lambda x: bin(x).count('1')
H0 = E['H0']; reps = E['reps']
cid = {r ^ h: i for i, r in enumerate(reps) for h in H0}
# are the 32 independent 6-sets the 32 translates of one?
S = E['indep6'][0]
trans = {tuple(sorted(cid[reps[i] ^ reps[t]] for i in S)) for t in range(32)}
res = dict(
    data_checks={k: r1[k] for k in ('cohn_li_check', 'rebuilt_check', 'shared_rows', 'core_size', 'core_identical', 'sym_diff', 'diffs_all_in_block')},
    admissible_plus=r1['admissible_plus'], admissible_minus=r1['admissible_minus'],
    admissible_sets_identical=r1['admissible_equal_sets'], admissible_set_is_linear_code_K=r1['K_linear'],
    K_weight_distribution=r1['K_weight_distribution'],
    block_rule=r1['blk_rule'] + '; inside K all nonzero distances are >=4 and even, so: same height <=> distance != 4, opposite heights <=> patterns distinct',
    lp=dict(alpha_upper_bound=lp['opt'] + 1, certificate_support_chars=1024 - len(lp['T']), zero_chars_T=len(lp['T']),
            extra_forbidden_differences=len(lp['strict']), H0_size=len(H0),
            H0_weight_distribution={str(k): v for k, v in sorted(Counter(pc(h) for h in H0).items())}),
    quotient_graph=dict(vertices=32, degree=sum(E['adj'][0])),
    max_independent_sets_per_height=E['n_indep6'], independent_7_coset_sets=E['n_indep7'],
    all_max_sets_are_translates_of_one=(set(map(tuple, E['indep6'])) == trans),
    valid_PN_pairs=E['n_pairs'], cohn_li_PN_cosets=E['CL'], rebuilt_PN_cosets=E['RB'],
    G_order=G['order'], G_structure='11520 coordinate permutations x 1024 sign vectors (= K) x e in {+1,-1}; contains -I',
    orbits=[dict(index=k, size=o['size'], stabiliser_order=o['stab'], rep=o['rep'],
                 global_ip_distribution=I['orbit%d' % k]['glob'],
                 per_vector_histogram_classes=I['orbit%d' % k]['per_vector_classes'],
                 per_vector_invariant_hash=I['orbit%d' % k]['per_hash']) for k, o in enumerate(O['orbits'])],
    cohn_li_file_orbit=O['CL_orbit'], rebuilt_file_orbit=O['RB_orbit'],
    file_invariant_hashes=dict(cohn_li=I['cohn_li_file']['per_hash'], rebuilt=I['rebuilt_file']['per_hash']),
    invariant_classes=len({I['orbit%d' % k]['per_hash'] for k in range(len(O['orbits']))}),
    conclusion='exactly 2 up to isometry (within this construction)')
json.dump(res, open(OUT + '/results.json', 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != 'orbits'}, indent=1))
