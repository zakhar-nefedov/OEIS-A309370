import os
import re
import subprocess
import sys


def cyc(q, *mults):
    maps = [lambda j: (j + 1) % q] + [lambda j, a=a: a * j % q for a in mults]
    return [[f(j) if j < q else j for j in range(n + 1)] for f in maps]


def f16(order):
    def times(x, y):
        r = 0
        for i in range(4):
            if y >> i & 1:
                r ^= x << i
        for d in (6, 5, 4):
            if r >> d & 1:
                r ^= 0b10011 << (d - 4)
        return r
    m = 1
    for _ in range(15 // order):
        m = times(m, 2)
    maps = [lambda j, b=b: j ^ b for b in (1, 2, 4, 8)] + [lambda j: times(j, m)]
    return [[f(j) if j < 16 else j for j in range(n + 1)] for f in maps]


if __name__ == "__main__":
    if len(sys.argv) < 6:
        sys.exit('usage: sweep.py n seconds restarts seed "cyc(13,3)" "f16(5)" ...')
    n, secs, restarts, seed = sys.argv[1:5]
    n = int(n)
    os.makedirs("runs", exist_ok=True)
    for expr in sys.argv[5:]:
        spec = " ; ".join(" ".join(map(str, p)) for p in eval(expr))
        r = subprocess.run(["./search", str(n), secs, seed, restarts, spec], capture_output=True, text=True, check=True)
        sizes = [int(s) for s in re.findall(r"restart (\d+)", r.stderr)]
        open(f"runs/n{n}_{expr}_{seed}.txt", "w").write(r.stdout)
        print(f"n={n} {expr:12s} {r.stderr.splitlines()[0]} best={max(sizes)} restarts={sizes}", flush=True)
