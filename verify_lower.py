"""Verify Sidon subsets of {0,1}^n directly from the definition (standard library only).

Usage:  python3 verify_lower.py FILE [FILE ...]
Accepts sidon_sets.txt ("n = 9, size 49, ..." followed by a line of integers) and the
"FOUND n=.. K=.. it=..: ..." lines printed by sidon_search. Exit status 0 iff all sets pass.
"""
import re, sys
from itertools import combinations

def vector(x, n):
    return tuple((x >> i) & 1 for i in range(n))

def check(n, size, S):
    """Return None if S is a Sidon set of the stated size, else a reason."""
    if len(S) != size: return f"stated size {size}, but {len(S)} elements"
    if len(set(S)) != len(S): return "repeated element"
    if not all(0 <= x < 2**n for x in S): return "element out of range"
    vec = {x: vector(x, n) for x in S}
    seen = {}
    for a, b in combinations(S, 2):          # sums a+a never collide with other sums
        s = tuple(p + q for p, q in zip(vec[a], vec[b]))
        if s in seen: return f"{a}+{b} = {seen[s][0]}+{seen[s][1]}"
        seen[s] = (a, b)
    assert len(seen) == size * (size - 1) // 2
    return None

def read(path):
    head = None
    for line in open(path, encoding="utf-8"):
        if m := re.match(r"FOUND n=(\d+) K=(\d+) it=\d+:(.*)", line):
            yield int(m[1]), int(m[2]), [int(t) for t in m[3].split()]
        elif m := re.match(r"n = (\d+), size (\d+)", line):
            head = int(m[1]), int(m[2])
        elif head and line.strip():
            yield *head, [int(t) for t in line.replace(",", " ").split()]
            head = None

if __name__ == "__main__":
    if len(sys.argv) < 2: sys.exit(__doc__)
    total = bad = 0
    for path in sys.argv[1:]:
        for n, size, S in read(path):
            why = check(n, size, S); total += 1; bad += why is not None
            print(f"n={n:2d} size={size:3d} pair sums={size*(size-1)//2:5d}  "
                  + ("OK" if why is None else "FAILED: " + why))
    print(f"{total - bad} of {total} sets verified")
    sys.exit(bad > 0 or total == 0)
