"""Linear programming bounds of Section 4 of the paper.

For a Sidon set S in {0,1}^n with |S| = K, the distance distribution N_d (number of ordered pairs at
Hamming distance d) satisfies N_0 = K, sum_d N_d = K^2, 0 <= N_d <= c_d for d >= 1, and the Delsarte
inequalities sum_d N_d K_k(d) >= 0. K is ruled out when this system is infeasible.

1. lp_bound(n, caps): the largest K that the linear program does not rule out, with the caps
   'both', 'diff' (difference cap only), 'sum' (sum cap only) or 'none-delsarte' (both caps, no
   Delsarte inequalities). This reproduces the table of Section 4.4 and b(n) of Theorem 1.3.
2. integer_bound(n): the same with N_d required to be integers (Section 4.3).
3. certificate(n, K): solves the dual problem of Theorem 4.3 with lambda = -1, then scales and
   rounds (alpha, lambda) to integers and checks V < 0 in exact integer arithmetic.
4. growth: the LP bound for n <= 40, and the slope of log2 b(n) (Section 4.4).
"""
import sys
from math import comb, log2
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds


def kraw(n, k, d):
    return sum((-1) ** j * comb(d, j) * comb(n - d, k - j) for j in range(k + 1))


def caps_of(n, K, caps):
    c = [K]
    for d in range(1, n + 1):
        diff, sm = comb(n, d) * 2 ** d, comb(n, d) * 2 ** (n + 1 - d)
        c.append({'both': min(diff, sm), 'diff': diff, 'sum': sm, 'none-delsarte': min(diff, sm)}[caps])
    return c


def feasible(n, K, caps='both', integer=False):
    """Is there a distance distribution N_0..N_n satisfying the constraints? (scaled by K^2)"""
    s = float(K) * K
    c = caps_of(n, K, caps)
    ub = [ci / s for ci in c]
    lb = [0.0] * (n + 1)
    lb[0] = ub[0] = K / s
    A_eq = [[1.0] * (n + 1)]
    b_eq = [1.0]
    A_ub, b_ub = [], []
    if caps != 'none-delsarte':
        for k in range(1, n + 1):
            A_ub.append([-kraw(n, k, d) / comb(n, k) for d in range(n + 1)])
            b_ub.append(0.0)
    if not integer:
        r = linprog(np.zeros(n + 1), A_ub=A_ub or None, b_ub=b_ub or None, A_eq=A_eq, b_eq=b_eq,
                    bounds=list(zip(lb, ub)), method='highs')
        return r.status == 0
    # integer version, unscaled
    cons = [LinearConstraint(np.ones((1, n + 1)), K * K, K * K)]
    if caps != 'none-delsarte':
        cons.append(LinearConstraint(np.array([[kraw(n, k, d) for d in range(n + 1)]
                                               for k in range(1, n + 1)], dtype=float), 0, np.inf))
    lo = np.zeros(n + 1); hi = np.array(c, dtype=float); lo[0] = hi[0] = K
    r = milp(np.zeros(n + 1), constraints=cons, integrality=np.ones(n + 1), bounds=Bounds(lo, hi))
    return r.status == 0


def lp_bound(n, caps='both', integer=False):
    lo, hi = 1, 2 ** n          # feasible(lo) holds; search the largest feasible K
    while not feasible(n, hi, caps, integer) and hi - lo > 1:
        mid = (lo + hi) // 2
        if feasible(n, mid, caps, integer): lo = mid
        else: hi = mid
    return hi if feasible(n, hi, caps, integer) else lo


def value(n, K, alpha, lam):
    """V of Theorem 4.3, exactly as in verify_upper.py."""
    V = lam * K * K
    for d in range(n + 1):
        c = K if d == 0 else comb(n, d) * min(2 ** d, 2 ** (n + 1 - d))
        V += c * max(0, sum(a * kraw(n, k, d) for k, a in alpha.items()) - lam)
    return V


def certificate(n, K, max_scale=400):
    """Dual of Theorem 4.3 with lambda = -1: minimise -K^2 + sum_d c_d t_d over alpha >= 0, t >= 0
    with t_d >= P(d) + 1. Then scale and round to integers and check V < 0 exactly."""
    c = caps_of(n, K, 'both')
    nv = n + (n + 1)                   # alpha_1..alpha_n, t_0..t_n
    obj = np.zeros(nv); obj[n:] = c
    A, b = [], []
    for d in range(n + 1):             # P(d) - t_d <= -1
        row = np.zeros(nv)
        for k in range(1, n + 1): row[k - 1] = kraw(n, k, d)
        row[n + d] = -1; A.append(row); b.append(-1.0)
    r = linprog(obj, A_ub=np.array(A), b_ub=np.array(b), bounds=[(0, None)] * nv, method='highs')
    if r.status != 0 or r.fun - K * K >= 0:
        return None
    alpha = r.x[:n]
    for s in range(1, max_scale + 1):
        a = {k + 1: int(round(s * x)) for k, x in enumerate(alpha) if round(s * x) > 0}
        V = value(n, K, a, -s)
        if V < 0:
            return a, -s, V
    return None


if __name__ == '__main__':
    print('Section 4.4 table: largest K not ruled out, n = 5..13')
    for caps in ('diff', 'sum', 'both', 'none-delsarte'):
        print(f'{caps:14s}', [lp_bound(n, caps) for n in range(5, 14)], flush=True)
    print('Theorem 1.3, b(n) for n = 2..20:', [lp_bound(n) for n in range(2, 21)], flush=True)
    print('Section 4.3, integer N_d, n = 2..13:', [lp_bound(n, integer=True) for n in range(2, 14)], flush=True)
    print('Certificates with K = b(n) + 1, found by rounding the dual solution:')
    for n in range(2, 21):
        K = lp_bound(n) + 1
        cert = certificate(n, K)
        print(f'  n={n:2d} K={K:5d}', cert if cert else 'no small rounded certificate found', flush=True)
    print('Section 4.4, growth of the LP bound:')
    bs = {n: lp_bound(n) for n in range(10, 41, 5)}
    print('  ', bs)
    ns = sorted(bs)
    slope = np.polyfit(ns, [log2(bs[n]) for n in ns], 1)[0]
    print(f'   least-squares slope of log2 b(n) for n = 10..40: {slope:.3f}')
