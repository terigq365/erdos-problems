"""Erdos 317 (second question), certificate per n: if some signed sum sum_k d_k/k (d_k in {-1,0,1})
equals +-1/L, L = lcm(1..n), then sum d_k L/k = +-1, so for each odd prime p in (n/2, n]:
d_p * (L/p) = +-1 (mod p), i.e. L/p = +-1 (mod p) (sign may differ per p).
So one odd prime p in (n/2, n] with L/p mod p not in {1, p-1} proves |sum| > 1/L for every nonzero sum."""
import sys
def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]
Nmax = int(sys.argv[1]); P = primes_upto(Nmax); isp = set(P)
L = 1; lo = 0; undecided = []
for n in range(2, Nmax + 1):
    # update L: multiply by q if n = q^k
    m = n; q = 0
    for p in P:
        if p * p > m: break
        if m % p == 0:
            while m % p == 0: m //= p
            q = p if m == 1 else -1
            break
    if q == 0: q = n          # n prime
    if q > 0: L *= q
    while P[lo] <= n // 2: lo += 1
    ok = False; i = lo
    while i < len(P) and P[i] <= n:
        p = P[i]; i += 1
        if p == 2: continue
        r = (L // p) % p
        if r != 1 and r != p - 1: ok = True; break
    if not ok: undecided.append(n)
print(f"n in [2,{Nmax}]: |nonzero signed sum| > 1/lcm certified for all but {len(undecided)} values: {undecided[:40]}")
