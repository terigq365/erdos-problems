"""Certify delta(N) > 1/lcm(1..N) for every N in a range.

Lemma (Sawin, erdosproblems.com/forum/thread/311, re-derived): let L = lcm(1..N). If
sum_{n in A} 1/n = 1 + e/L with e = +-1, multiply by L: sum_{n in A} L/n = L + e. For a prime
p in (N/2, N], p divides L exactly once and every L/n with n != p is divisible by p, so
reducing mod p gives [p in A] * (L/p) = e (mod p). Hence p must be in A and L/p = e (mod p)
for every such prime, with one common sign e. So delta(N) = 1/L forces all r_p := L/p mod p
into {+1} or all into {-1}. If two primes in (N/2, N] break this, delta(N) > 1/L.
(N with no prime in (N/2, N] do not occur for N >= 2, by Bertrand's postulate.)
"""
import sys

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

def prime_power_base(n, P):
    """q if n = q^k for a prime q and k >= 1, else 0."""
    for q in P:
        if q * q > n:
            return n              # no factor up to sqrt(n): n is prime
        if n % q == 0:
            while n % q == 0: n //= q
            return q if n == 1 else 0
    return n

def main(Nmax):
    P = primes_upto(Nmax)
    isp = set(P)
    L = 1
    lo = 0                       # index of first prime > N/2
    undecided = []
    for N in range(2, Nmax + 1):
        # update L = lcm(1..N): multiply by q if N is a power of a prime q
        q = prime_power_base(N, P)
        if q: L *= q
        while P[lo] <= N // 2: lo += 1
        res = set()
        ok = False
        window = []
        i = lo
        while i < len(P) and P[i] <= N:
            p = P[i]; i += 1
            window.append(p)
            r = (L // p) % p
            if p == 2:
                continue              # mod 2, +1 and -1 coincide: p = 2 fits either sign
            r = r if r <= 1 else (r - p if r == p - 1 else r)
            res.add(r)
            if not (res <= {1} or res <= {-1}):
                ok = True; break
        if not ok:
            undecided.append((N, sorted(res), window))
    return undecided

if __name__ == "__main__":
    Nmax = int(sys.argv[1])
    u = main(Nmax)
    print(f"N in [2, {Nmax}]: delta(N) > 1/lcm(1..N) certified for all but {len(u)} values")
    for N, res, w in u[:40]:
        print("  undecided N =", N, "residues", res, "primes in (N/2,N]:", w)
