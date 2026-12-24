"""Writes the dreadnaut (nauty) input files for Sections 3 and 7, runs them, and checks the orders.

bad4_n.dre, n = 3..6: incidence graph of the hypergraph of bad 4-sets of {0,1}^n (points against
    bad 4-sets, in two colour classes). Its automorphism group is that of the hypergraph, because
    different bad 4-sets have different points. Expected order 2^n (n+1)!.
set_n.dre, n = 7..14: the folded (n+1)-cube on {0,1}^n (x is joined to x^e_i and to its
    complement) with the points of the set as one colour class. For n >= 4 the automorphism group
    of the folded cube is F_2^n x| S_{n+1}, so the coloured group is the full symmetry group of
    the set. Expected orders: 8 for the 24-set of Section 5, and the orders of the group table.
Usage: python3 make_nauty.py [path to dreadnaut]
"""
import os, re, subprocess, sys
from collections import defaultdict
from math import factorial
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'code'))
from verify_lower import A7, REPS, GENS, orbits

DREADNAUT = sys.argv[1] if len(sys.argv) > 1 else 'dreadnaut'


def bad4(n):
    groups = defaultdict(list)
    for a in range(2 ** n):
        for b in range(a + 1, 2 ** n):
            groups[(a & b, a | b)].append((a, b))
    return sorted({tuple(sorted(p + q)) for L in groups.values() for i, p in enumerate(L) for q in L[:i]})


def write(name, nv, adj, first, printaut=False):
    """first = vertices of the first colour class."""
    with open(name, 'w') as f:
        f.write(f"At {'+a' if printaut else '-a'} -m n={nv} g\n")
        for v, nb in enumerate(adj):
            if nb: f.write(f"{v}:{' '.join(map(str, nb))};\n")
        f.write(".\nf=[" + ",".join(map(str, first)) + "]\nx\nq\n")


def run(name):
    out = subprocess.run([DREADNAUT], stdin=open(name), capture_output=True, text=True).stdout
    m = re.search(r'grpsize=([0-9.e+]+)', out)
    return float(m.group(1)), out


ok = True
for n in range(3, 7):
    B = bad4(n); N = 2 ** n
    assert len(B) == (6 ** n - 2 * 4 ** n + 2 ** n) // 8
    adj = [[] for _ in range(N + len(B))]
    for i, q in enumerate(B):
        for v in q: adj[v].append(N + i)
    write(f'bad4_{n}.dre', N + len(B), adj, range(N))
    g, _ = run(f'bad4_{n}.dre'); want = 2 ** n * factorial(n + 1); ok &= g == want
    print(f'bad 4-sets, n={n}: {len(B)} sets, group order {g:.0f}, expected 2^n(n+1)! = {want}', flush=True)

ORDER = {7: 8, 8: 3, 9: 10, 10: 12, 11: 12, 12: 39, 13: 42, 14: 39}
for n in range(7, 15):
    S = A7 if n == 7 else sorted(set().union(*orbits(n)))
    N = 2 ** n
    adj = [[y for y in [x ^ (1 << i) for i in range(n)] + [x ^ (N - 1)] if y > x] for x in range(N)]
    write(f'set_{n}.dre', N, adj, S, printaut=(n == 7))
    g, out = run(f'set_{n}.dre'); ok &= g == ORDER[n]
    print(f'set of size {len(S)}, n={n}: full symmetry group of order {g:.0f}, expected {ORDER[n]}', flush=True)
    if n == 7:
        # action of the generators on the 8 coordinates 0..7 (7 = extra)
        gen = [1 << i for i in range(7)] + [127]
        perms = []
        for block in re.split(r'\n(?! )', out):
            cyc = re.findall(r'\(([\d\s]+)\)', block)
            if not cyc: continue
            p = list(range(N))
            for c in cyc:
                c = list(map(int, c.split()))
                for a, b in zip(c, c[1:] + c[:1]): p[a] = b
            perms.append([gen.index(p[g] ^ p[0]) for g in gen])
        seen, todo = {0}, [0]
        while todo:
            i = todo.pop()
            for q in perms:
                if q[i] not in seen: seen.add(q[i]); todo.append(q[i])
        # group generated on coordinates: count elements fixing the extra coordinate
        G, todo = {tuple(range(8))}, [tuple(range(8))]
        while todo:
            h = todo.pop()
            for q in perms:
                r = tuple(q[i] for i in h)
                if r not in G: G.add(r); todo.append(r)
        vis = sum(1 for h in G if h[7] == 7)
        ok &= len(seen) == 8 and vis == 1
        print(f'   transitive on the 8 coordinates: {len(seen) == 8}; order on coordinates {len(G)}, '
              f'elements fixing the extra coordinate: {vis}', flush=True)
print('all orders as stated in the paper' if ok else 'SOME ORDERS DIFFER')
