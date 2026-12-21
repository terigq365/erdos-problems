"""Stronger certified lower bound: use every prime p in (N/(J+1), N], not just (N/2, N].

delta(N) = m/L, L = lcm(1..N), m >= 1, and sum_{n in A} L/n = L + e*m with e = +-1.
For a prime p > sqrt(N): p || L, and p | L/n unless p | n. The multiples of p in [1, N] are
p, 2p, ..., jp with j = floor(N/p). So mod p:
    e*m = (L/p) * s,   s = sum_{i in S} 1/i (mod p),  S = {i <= j : i*p in A}.
Hence m mod p lies in e * T_p, T_p = { r_p * s : S subset of {1..j} },  r_p = (L/p) mod p.
CRT over the chosen primes (product W) gives m = e * X (mod W) for some choice; the least positive
such value m_min is a certified lower bound: delta(N) >= m_min / L.
"""
import math, sys, bisect
from fractions import Fraction
from itertools import combinations

def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % q for q in range(2, int(p**0.5) + 1))]

def lcm_upto(N):
    L = 1
    for n in range(1, N + 1): L = L * n // math.gcd(L, n)
    return L

def choice_sets(N, J):
    L = lcm_upto(N)
    ps = [p for p in primes_upto(N) if p * (J + 1) > N and p * p > N]
    W = 1
    for p in ps: W *= p
    sets = []
    for p in ps:
        j = N // p
        r = (L // p) % p
        T = set()
        for k in range(j + 1):
            for S in combinations(range(1, j + 1), k):
                s = sum(pow(i, p - 2, p) for i in S) % p
                T.add(r * s % p)
        Wp = W // p
        lift = Wp * pow(Wp % p, p - 2, p) % W           # 1 mod p, 0 mod the other primes
        sets.append(sorted({t * lift % W for t in T}))
    return L, W, ps, sets

def all_sums(sets, W):
    out = {0}
    for S in sets:
        out = {(a + b) % W for a in out for b in S}
    return out

def m_min(N, J=2, brute=False):
    L, W, ps, sets = choice_sets(N, J)
    best = W
    if brute:
        for X in all_sums(sets, W):
            for e in (1, -1):
                u = e * X % W
                if 0 < u < best: best = u
        return best, L, W, ps
    # split so both halves have similar sizes
    sizes = [len(S) for S in sets]
    tot = 1
    for z in sizes: tot *= z
    acc = 1; h = 0
    while h < len(sets) and acc * acc * sizes[h] * sizes[h] <= tot:
        acc *= sizes[h]; h += 1
    S1 = all_sums(sets[:h], W)
    S2 = sorted(all_sums(sets[h:], W))
    for a in S1:
        t = (-a) % W
        i = bisect.bisect_right(S2, t)
        cand = S2[i] if i < len(S2) else next((x for x in S2 if x != t), None)
        if cand is not None:
            v = (cand - t) % W
            if 0 < v < best: best = v
        i = bisect.bisect_left(S2, t) - 1
        cand = S2[i] if i >= 0 else next((x for x in reversed(S2) if x != t), None)
        if cand is not None:
            v = (t - cand) % W
            if 0 < v < best: best = v
    return best, L, W, ps

if __name__ == "__main__":
    J = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    exact = {}
    try:
        exact = {int(l.split()[0]): Fraction(l.split()[1]) for l in open("delta_table.tsv") if l.strip()}
    except FileNotFoundError:
        pass
    for N in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        m, L, W, ps = m_min(N, J)
        lb = Fraction(m, L)
        line = f"{N}\tprimes={len(ps)}\tbound rate={-math.log(lb)/N:.4f}"
        if N in exact:
            assert lb <= exact[N], (N, lb, exact[N])
            line += f"\ttrue rate={-math.log(exact[N])/N:.4f}\tdelta/bound={float(exact[N]/lb):.3g}"
        print(line, flush=True)
