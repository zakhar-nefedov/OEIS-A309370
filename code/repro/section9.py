"""Section 9: Sidon sets in {0,1}^8 invariant under a symmetry of order 7, 5 or 3."""
import subprocess, sys, time
from itertools import combinations
from encode import invariant_cnf, write_cnf
CADICAL, LIMIT = sys.argv[1], int(sys.argv[2])
CASES = [('7+1+1', [[0, 1, 2, 3, 4, 5, 6]], 34), ('5+1+1+1+1', [[0, 1, 2, 3, 4]], 34),
         ('3+3+3', [[0, 1, 2], [3, 4, 5], [6, 7, 8]], 34), ('3+3+3', [[0, 1, 2], [3, 4, 5], [6, 7, 8]], 35)]
print('CaDiCaL', subprocess.run([CADICAL, '--version'], capture_output=True, text=True).stdout.strip())
for name, cyc, size in CASES:
    orb, nv, cl = invariant_cnf(cyc, size)
    path = f"n8_type_{name.replace('+', '_')}_size_{size}.cnf"
    write_cnf(path, nv, cl, f'Sidon set in {{0,1}}^8, cycle type {name}, at least {size} points')
    t = time.time()
    r = subprocess.run([CADICAL, '-q', '-t', str(LIMIT), path], capture_output=True, text=True)
    t = time.time() - t
    res = {10: 'SATISFIABLE', 20: 'UNSATISFIABLE', 0: f'not decided within {LIMIT} s'}[r.returncode]
    print(f'type {name}: {len(orb)} orbits, size >= {size}: {res} ({t:.2f} s)', flush=True)
    if r.returncode == 10:
        true = {int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
        S = sorted(x for i, o in enumerate(orb) if i + 1 in true for x in o)
        sums = {int(f'{a:b}', 4) + int(f'{b:b}', 4) for a, b in combinations(S, 2)}
        assert len(S) >= size and len(sums) == len(S) * (len(S) - 1) // 2
        print(f'   set of size {len(S)}, checked: {S}')
