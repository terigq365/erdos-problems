"""Independent spot-check of beats_trivial.py: for random N, rebuild lcm(1..N) from prime
powers (no incremental update) and exhibit a certificate: either a prime p in (N/2, N],
p odd, with L/p mod p not in {1, p-1}, or two odd primes there whose residues are 1 and p-1."""
import random, sys

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def lcm_upto(N, P):
    L = 1
    for q in P:
        if q > N: break
        e = q
        while e * q <= N: e *= q
        L *= e
    return L

def certificate(N, P):
    L = lcm_upto(N, P)
    plus = minus = None
    for p in P:
        if p <= N // 2 or p == 2: continue
        if p > N: break
        r = (L // p) % p
        if r not in (1, p - 1):
            return f"p={p}: L/p = {r} mod p"
        if r == 1: plus = p
        else: minus = p
        if plus and minus:
            return f"p={plus}: +1, p={minus}: -1"
    return None

if __name__ == "__main__":
    Nmax, k = int(sys.argv[1]), int(sys.argv[2])
    P = primes_upto(Nmax)
    random.seed(311)
    sample = sorted(random.sample(range(5, Nmax + 1), k)) + [5, 6, 7, Nmax]
    bad = [N for N in sample if certificate(N, P) is None]
    print(f"checked {len(sample)} values of N in [5, {Nmax}] independently; failures: {bad}")
    for N in sample[:5] + sample[-3:]:
        print("  N =", N, "->", certificate(N, P))
