import sys, itertools
def check(n, S):
    S = sorted(set(S)); assert all(0 <= x < 2**n for x in S)
    vec = lambda x: tuple((x >> i) & 1 for i in range(n))
    seen = {}
    for a, b in itertools.combinations(S, 2):
        s = tuple(p + q for p, q in zip(vec(a), vec(b)))
        if s in seen: return False, (a, b, *seen[s])
        seen[s] = (a, b)
    return True, len(S)
for line in open(sys.argv[1]):
    if line.startswith("FOUND"):
        head, nums = line.split(":")
        n = int(head.split()[1][2:]); S = list(map(int, nums.split()))
        print(n, len(S), len(set(S)), check(n, S))
