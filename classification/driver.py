import numpy as np, os, subprocess, time, sys
T0 = time.time(); BUDGET = float(sys.argv[1]) if len(sys.argv) > 1 else 240
CH = 4000
if not os.path.exists('lev2.bin'):
    subprocess.run(['./a7', 'classify', '13', '-', 'lev2.bin'], check=True, capture_output=True)
for L in range(2, 16):
    nxt = f'lev{L+1}.bin'
    if os.path.exists(nxt): continue
    lev = np.fromfile(f'lev{L}.bin', dtype=np.uint64)
    nch = (len(lev) + CH - 1) // CH
    os.makedirs(f'ch{L}', exist_ok=True)
    for i in range(nch):
        out = f'ch{L}/out{i}.bin'
        if os.path.exists(out): continue
        if time.time() - T0 > BUDGET: print(f'level {L}: chunk {i}/{nch}, stopping'); sys.exit(0)
        lev[i*CH:(i+1)*CH].tofile(f'ch{L}/in.bin')
        subprocess.run(['./a7', 'classify', '13', f'ch{L}/in.bin', out + '.tmp'], check=True, capture_output=True)
        os.rename(out + '.tmp', out)
    parts = [np.fromfile(f'ch{L}/out{i}.bin', dtype=np.uint64) for i in range(nch)]
    u = np.unique(np.concatenate(parts)) if parts else np.array([], dtype=np.uint64)
    u.tofile(nxt)
    print(f'{nxt}: {len(u)} classes from {len(lev)}  (t={time.time()-T0:.0f}s)', flush=True)
print('done')
