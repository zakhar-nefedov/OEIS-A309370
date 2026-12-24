"""CNF encodings used in Sections 5.4 and 9."""
from collections import defaultdict


def bad4(n):
    """All bad 4-sets of {0,1}^n: a + b = c + d with four distinct points."""
    groups = defaultdict(list)
    for a in range(2 ** n):
        for b in range(a + 1, 2 ** n):
            groups[(a & b, a | b)].append((a, b))
    return [p + q for L in groups.values() for i, p in enumerate(L) for q in L[:i]]


def at_least(weights, k, first_free):
    """Clauses for sum_i weights[i] * (variable i+1) >= k. The auxiliary variable s[i][j] implies
    that the first i items have total weight at least j."""
    clauses, nxt, prev = [], first_free, {}          # prev[j]: variable for s[i-1][j]
    for i, w in enumerate(weights):
        cur = {}
        for j in range(1, k + 1):
            cur[j] = nxt; nxt += 1
            base = [-cur[j]] + ([prev[j]] if j in prev else [])
            clauses.append(base + [i + 1])
            if j - w > 0:
                clauses.append(base + ([prev[j - w]] if (j - w) in prev else []))
        prev = cur
    clauses.append([prev[k]])
    return clauses, nxt - 1


def write_cnf(path, nvars, clauses, comment):
    with open(path, 'w') as f:
        f.write(f'c {comment}\np cnf {nvars} {len(clauses)}\n')
        f.writelines(' '.join(map(str, c)) + ' 0\n' for c in clauses)


BAD6 = None


def extension_cnf(B, target):
    """Section 5.4: is there a Sidon set A' in {0,1}^6 with |A'| = target - |B'| and
    D(A') disjoint from D(B')? Variable v+1 says that the point v is in A'."""
    global BAD6
    if BAD6 is None: BAD6 = [[-(v + 1) for v in q] for q in bad4(6)]
    diff = lambda x, y: (x & ~y, y & ~x)
    D = {diff(x, y) for x in B for y in B if x != y}
    clauses = list(BAD6)
    clauses += [[-(a + 1), -(b + 1)] for a in range(64) for b in range(a + 1, 64) if diff(a, b) in D]
    card, nv = at_least([1] * 64, target - len(B), 65)
    return nv, clauses + card


def orbits8(cycles):
    """Orbits on {0,1}^8 of phi_p, where p is the product of the given cycles on 0..8 (8 = extra)."""
    p = list(range(9))
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]): p[i] = j
    def phi(x):
        y = sum(1 << p[i] for i in range(8) if x >> i & 1)
        return y ^ 511 if y >> 8 & 1 else y
    orb, seen = [], set()
    for x in range(256):
        if x in seen: continue
        o = [x]
        while phi(o[-1]) != x: o.append(phi(o[-1]))
        seen |= set(o); orb.append(o)
    return orb


def invariant_cnf(cycles, size):
    """Section 9: is there a Sidon set in {0,1}^8 with at least `size` points that is a union of
    orbits of phi_p? Variable i+1 says that orbit i is contained in the set."""
    orb = orbits8(cycles)
    idx = {x: i for i, o in enumerate(orb) for x in o}
    cl = {tuple(sorted({idx[v] for v in q})) for q in bad4(8)}
    clauses = [[-(i + 1) for i in c] for c in sorted(cl)]
    card, nv = at_least([len(o) for o in orb], size, len(orb) + 1)
    return orb, nv, clauses + card
