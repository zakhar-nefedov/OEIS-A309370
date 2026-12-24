import sys
from collections import Counter
from itertools import combinations


def cyc(n, q, a=1):
    return [([(i + 1) % q if i < q else i for i in range(n + 1)], 0),
            ([a * i % q if i < q else i for i in range(n + 1)], 0)]


GENS = {
    8: [([1, 2, 0, 4, 5, 3, 7, 8, 6], 0)],
    9: [([1, 2, 3, 4, 5, 6, 7, 8, 9, 0], 1)],
    10: [([1, 2, 3, 4, 5, 0, 7, 8, 6, 10, 9], 0), ([0, 5, 4, 3, 2, 1, 8, 7, 6, 10, 9], 0)],
    11: cyc(11, 12), 12: cyc(12, 13, 3), 13: cyc(13, 14, 9), 14: cyc(14, 13, 3), 15: cyc(15, 13, 3),
    16: cyc(16, 17, 2), 17: cyc(17, 17, 2), 18: cyc(18, 19, 4), 19: cyc(19, 19, 4), 20: cyc(20, 19, 4),
}
REPS = {
    8: [14, 26, 30, 63, 65, 72, 80, 86, 89, 98, 111, 124],
    9: [8, 10, 50, 90, 92],
    10: [0, 63, 64, 91, 110, 199, 222, 237, 448, 457, 469, 479, 512, 542, 589, 599, 636],
    11: [13, 47, 75, 113, 291, 345, 397, 421, 585, 819],
    12: [0, 11, 143, 237, 427, 663],
    13: [59, 83, 157, 339, 487, 559, 1397, 1419, 5461],
    14: [0, 101, 245, 415, 663, 1917, 3039, 8192, 8217, 8365, 8423, 8829, 9143, 16383],
    15: [159, 161, 177, 623, 985, 1003, 8191, 8192, 8573, 8689, 9133, 16383, 16384, 16827, 16873,
         17215, 17743, 18175, 24595, 25035, 25303, 32767],
    16: [0, 99, 335, 381, 3307, 4571],
    17: [0, 591, 1135, 1317, 1911, 2015, 2491, 7151, 11683, 12195, 13515, 14331, 131071],
    18: [0, 659, 991, 2985, 3741, 4003, 4041, 9583, 22427],
    19: [1421, 1891, 6749, 9583, 12103, 12633, 16227, 16253, 17087, 21501, 25845, 47039, 130527, 524287],
        20: [191, 943, 3711, 4247, 10223, 14715, 22419, 25845, 26599, 32507, 63903, 524287, 524288,
         525293, 525493, 530911, 531429, 539631, 540109, 1048575],
}
A7 = [3, 13, 17, 24, 30, 38, 39, 44, 51, 59, 64, 71, 74, 86, 90, 93, 95, 96, 107, 108, 111, 113, 114,
      116]
SIZE = {8: 34, 9: 50, 10: 79, 11: 101, 12: 144, 13: 211, 14: 302, 15: 408, 16: 545, 17: 784,
        18: 1103, 19: 1502, 20: 2150}


def act(p, t, x, n):
    y = sum(1 << p[i] for i in range(n) if x >> i & 1)
    if y >> n & 1:
        y ^= 2 ** (n + 1) - 1
    return y ^ t


def closure(start, step):
    seen, todo = {start}, [start]
    while todo:
        for y in step(todo.pop()):
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def orbits(n):
    return [closure(x, lambda y: [act(p, t, y, n) for p, t in GENS[n]]) for x in REPS[n]]


def group_order(n):
    frame = (0,) + tuple(1 << i for i in range(n))
    return len(closure(frame, lambda f: [tuple(act(p, t, x, n) for x in f) for p, t in GENS[n]]))


def is_sidon(S):
    digits = [int(f"{x:b}", 4) for x in S]
    sums = {a + b for a, b in combinations(digits, 2)}
    return len(set(S)) == len(S) and len(sums) == len(S) * (len(S) - 1) // 2


def read(path):
    lines = open(path).read().split("\n")
    return {int(l[4:].split(",")[0]): [int(v) for v in lines[i + 1].split(",")]
            for i, l in enumerate(lines) if l.startswith("n = ")}


if __name__ == "__main__":
    write = sys.argv[1:2] == ["--write"]
    listed = read(sys.argv[1]) if len(sys.argv) == 2 else None
    out = []
    assert is_sidon([0, 1, 2, 4, 7]) and not is_sidon([0, 1, 2, 3]) and not is_sidon([0, 1, 1])
    assert len(A7) == 24 and max(A7) < 2 ** 7 and is_sidon(A7)
    print(f"n={7:2d} size={len(A7):4d} pair sums={len(A7) * 23 // 2:7d} (set of Section 5) SIDON", flush=True)
    for n in REPS:
        orb = orbits(n)
        S = sorted(set().union(*orb))
        assert len(S) == SIZE[n] == sum(map(len, orb)) and 0 <= S[0] and S[-1] < 2 ** n
        assert is_sidon(S) and not is_sidon(sorted({0, 1, 2, 3} | set(S)))
        assert listed is None or listed[n] == S
        lens = " ".join(f"{l}^{c}" for l, c in sorted(Counter(map(len, orb)).items()))
        print(f"n={n:2d} size={len(S):4d} pair sums={len(S) * (len(S) - 1) // 2:7d} "
              f"group order={group_order(n):3d} orbits={lens}  SIDON", flush=True)
        out.append(f"n = {n}, size {len(S)}\n" + ", ".join(map(str, S)) + "\n")
    out.insert(0, f"n = 7, size {len(A7)}\n" + ", ".join(map(str, A7)) + "\n")
    if write:
        open(sys.argv[2], "w").write("\n".join(out))
    print("all sets verified" + ("" if listed is None else " and equal to the listed sets"))
