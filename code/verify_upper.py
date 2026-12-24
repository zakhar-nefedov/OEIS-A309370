from math import comb

CERT = {
    2: (4, {}, -1), 3: (6, {}, -1), 4: (8, {}, -1), 5: (13, {5: 1}, -1),
    6: (18, {1: 1, 2: 1}, -3), 7: (26, {1: 1, 2: 1, 7: 1}, -3),
    8: (39, {1: 1, 2: 1, 7: 1, 8: 1}, -3), 9: (60, {1: 4, 2: 3, 7: 1}, -12),
    10: (92, {1: 4, 2: 4, 7: 1, 8: 1}, -15), 11: (147, {1: 10, 2: 6, 3: 2, 4: 1}, -20),
    12: (216, {1: 5, 2: 5, 3: 1, 4: 1}, -15), 13: (317, {1: 5, 2: 5, 3: 1, 4: 1, 13: 1}, -15),
    14: (465, {1: 5, 2: 5, 3: 1, 4: 1, 13: 1, 14: 1}, -15),
    15: (685, {1: 5, 2: 5, 3: 1, 4: 1, 13: 1, 14: 1, 15: 5}, -15),
    16: (1028, {1: 5, 2: 5, 3: 1, 4: 1, 13: 1, 14: 1, 15: 5, 16: 5}, -15),
    17: (1613, {1: 5, 2: 5, 3: 1, 4: 1, 13: 1, 14: 1, 15: 5, 16: 5, 17: 15}, -15),
    18: (2511, {1: 120, 2: 120, 3: 35, 4: 35, 5: 6, 6: 6, 15: 1, 16: 1}, -315),
    19: (3663, {1: 135, 2: 120, 3: 40, 4: 35, 5: 7, 6: 6, 15: 2, 16: 1, 17: 5}, -315),
    20: (5376, {1: 135, 2: 135, 3: 40, 4: 40, 5: 7, 6: 7, 15: 2, 16: 2, 17: 5, 18: 5}, -350),
}


def kraw(n, k, d):
    return sum((-1) ** j * comb(d, j) * comb(n - d, k - j) for j in range(k + 1))


def value(n, K, alpha, lam):
    V = lam * K * K
    for d in range(n + 1):
        c = K if d == 0 else comb(n, d) * min(2 ** d, 2 ** (n + 1 - d))
        V += c * max(0, sum(a * kraw(n, k, d) for k, a in alpha.items()) - lam)
    return V


if __name__ == "__main__":
    ok = True
    for n, (K, alpha, lam) in CERT.items():
        V = value(n, K, alpha, lam)
        good = V < 0 and all(a >= 0 for a in alpha.values())
        ok &= good
        print(f"n={n:2d}  a(n) <= {K - 1:3d}  V={V:6d}  {'OK' if good else 'FAILED'}")
    print("all certificates verified" if ok else "SOME CERTIFICATES FAILED")
    raise SystemExit(not ok)
