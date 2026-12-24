"""Section 5.4, SAT cross-check. Samples representatives with a fixed seed, writes the encodings,
solves them with CaDiCaL and compares with the extension search of a7.c. Resumable: finished
cases are read back from section5_4.csv.
Usage: python3 section5_4.py CADICAL SECONDS"""
import csv, hashlib, os, random, subprocess, sys, time
from array import array
from encode import extension_cnf, write_cnf
CADICAL, BUDGET = sys.argv[1], float(sys.argv[2]); T0 = time.time()

def sample(k, m, seed):
    a = array('Q'); data = open(f'../classification/lev{k}.bin', 'rb').read(); a.frombytes(data)
    return random.Random(seed).sample(list(a), m)
pts = lambda m: [v for v in range(64) if m >> v & 1]

plan = [(13, r, K) for K in (21, 22) for r in sample(13, 400, 2026)]
plan += [(k, r, 25) for k in (13, 14, 15) for r in sample(k, 300, 2026 + k)]
# extension search on the same representatives
array('Q', sample(13, 400, 2026)).tofile(open('sample13.bin', 'wb'))
ext = {}
for K in (21, 22):
    out = subprocess.run(['./a7', 'extend', str(K), 'sample13.bin'], capture_output=True, text=True).stdout
    ext[K] = {sum(1 << int(v) for v in l[3:].split(';')[0].split()) for l in out.splitlines() if l.startswith('B =')}
done = {}
if os.path.exists('section5_4.csv'):
    for r in csv.DictReader(open('section5_4.csv')): done[int(r['size']), int(r['mask']), int(r['target'])] = r
new = not done
f = open('section5_4.csv', 'a'); w = csv.writer(f)
if new: w.writerow(['size', 'mask', 'target', 'sat', 'seconds', 'cnf_sha256'])
for k, r, K in plan:
    if (k, r, K) in done: continue
    if time.time() - T0 > BUDGET: break
    B = pts(r); nv, cl = extension_cnf(B, K)
    write_cnf('tmp.cnf', nv, cl, f'extension of {B} to target {K}')
    t = time.time(); p = subprocess.run([CADICAL, '-q', 'tmp.cnf'], capture_output=True, text=True); t = time.time() - t
    if p.returncode == 10:   # check the witness
        true = {int(x) for l in p.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0}
        A = [v for v in range(64) if v + 1 in true]; S = A + [v + 64 for v in B]
        e = [int(f'{x:b}', 4) for x in S]; s = {e[i] + e[j] for i in range(len(e)) for j in range(i)}
        assert len(S) >= K and len(s) == len(S) * (len(S) - 1) // 2
    assert p.returncode in (10, 20)
    row = [k, r, K, int(p.returncode == 10), f'{t:.3f}', hashlib.sha256(open('tmp.cnf', 'rb').read()).hexdigest()]
    w.writerow(row); f.flush(); done[k, r, K] = dict(zip(['size', 'mask', 'target', 'sat', 'seconds'], map(str, row)))
n = sum(p in done for p in plan)
print(f'{n} of {len(plan)} cases solved')
for K in (21, 22):
    c = [(r, int(done[13, r, K]['sat'])) for k, r, KK in plan if KK == K and (k, r, K) in done]
    print(f'target {K}: {len(c)} cases, {sum(s for _, s in c)} satisfiable, extension search finds {len(ext[K])} of 400, '
          f'disagreements: {sum(s != (r in ext[K]) for r, s in c)}')
for k in (13, 14, 15):
    c = [int(done[k, r, 25]['sat']) for kk, r, K in plan if K == 25 and kk == k and (k, r, 25) in done]
    print(f'target 25, size {k}: {len(c)} cases, {sum(c)} satisfiable')
