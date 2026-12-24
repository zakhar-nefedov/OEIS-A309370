from collections import defaultdict
from itertools import combinations, combinations_with_replacement


def tau(x, n):
    return x ^ ((1 << n) - 1) ^ 1 if x & 1 else x


def vsum(m, n):
    return tuple(sum(x >> c & 1 for x in m) for c in range(n))


def sums(h, n):
    g = defaultdict(list)
    for m in combinations_with_replacement(range(1 << n), h):
        g[vsum(m, n)].append(m)
    return g


def minimal_bad(groups):
    bad = {frozenset(a) | frozenset(b) for L in groups.values() for a, b in combinations(L, 2)}
    out = []
    for B in sorted(bad, key=len):
        if not any(m <= B for m in out):
            out.append(B)
    return set(out)


def proof_split(A, B, n):
    A2 = sorted([tau(x, n) for x in A if not x & 1] + [tau(x, n) for x in B if x & 1])
    B2 = sorted([tau(x, n) for x in B if not x & 1] + [tau(x, n) for x in A if x & 1])
    return tuple(A2), tuple(B2)


def uniquely_decodable(C1, C2, n):
    s = [vsum((a, b), n) for a in C1 for b in C2]
    return len(set(s)) == len(s)


def pair_counterexample():
    for n in range(2, 4):
        for k in range(2, 1 << n):
            for C1 in combinations(range(1 << n), 2):
                for C2 in combinations(range(1 << n), k):
                    D1, D2 = [tau(x, n) for x in C1], [tau(x, n) for x in C2]
                    if uniquely_decodable(C1, C2, n) and not uniquely_decodable(D1, D2, n):
                        return n, C1, C2, D1, D2


if __name__ == "__main__":
    for h, nmax in ((2, 6), (3, 5), (4, 4)):
        for n in range(2, nmax + 1):
            groups = sums(h, n)
            M = minimal_bad(groups)
            assert {frozenset(tau(x, n) for x in B) for B in M} == M
            count = 0
            for L in groups.values():
                for A, B in combinations(L, 2):
                    A2, B2 = proof_split(A, B, n)
                    assert len(A2) == h == len(B2) and A2 != B2 and vsum(A2, n) == vsum(B2, n)
                    count += 1
            print(f"B_{h}, n={n}: {len(M)} minimal non-B_{h} sets permuted, {count} collisions split correctly")
    n, *codes = pair_counterexample()
    print(f"UD pair not preserved, n={n}:", *([format(x, f"0{n}b")[::-1] for x in C] for C in codes))
    print("all checks passed")
