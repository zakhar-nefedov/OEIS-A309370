"""LRAT proofs for the two unsatisfiable cases of Section 9, checked with lrat-check (drat-trim)."""
import subprocess, sys
CADICAL, CHECK = sys.argv[1], sys.argv[2]
for t in ('7_1_1', '5_1_1_1_1'):
    b = f'n8_type_{t}_size_34'
    subprocess.run([CADICAL, '-q', '--lrat', '--no-binary', b + '.cnf', b + '.lrat'], capture_output=True)
    r = subprocess.run([CHECK, b + '.cnf', b + '.lrat'], capture_output=True, text=True)
    lines = [l for l in (r.stdout + r.stderr).splitlines() if 'VERIF' in l.upper() or 'FAIL' in l.upper()]
    print(b, sum(1 for _ in open(b + '.lrat')), 'proof lines:', '; '.join(lines) or r.stdout[-200:], 'rc', r.returncode)
