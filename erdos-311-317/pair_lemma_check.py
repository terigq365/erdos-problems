"""Check, for 100 <= N1 <= Nmax and N2 = floor(r*N1) (the worst case, since log Pi falls and log Q
rises with N2), that  log Pi > log(Q + 1),  where
  Pi = product of odd primes in (N2/2, N1],   Q = lcm(1..N2)/lcm(1..N1).
Computed with exact integer bit lengths for the final verdict on borderline cases."""
import math, sys
Nmax, r = int(sys.argv[1]), float(sys.argv[2])
M = int(r * Nmax) + 2
s = bytearray([1]) * (M + 1); s[0:2] = b"\0\0"
for i in range(2, int(M**0.5) + 1):
    if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
theta = [0.0] * (M + 1); psi = [0.0] * (M + 1)
lam = [0.0] * (M + 1)                      # von Mangoldt
for p in range(2, M + 1):
    if s[p]:
        q = p
        while q <= M: lam[q] = math.log(p); q *= p
for n in range(1, M + 1):
    theta[n] = theta[n-1] + (math.log(n) if s[n] else 0.0)
    psi[n] = psi[n-1] + lam[n]
fails = []; worst = 1e9
for N1 in range(100, Nmax + 1):
    N2 = int(r * N1)
    logPi = theta[N1] - theta[N2 // 2] - (math.log(2) if N2 // 2 < 2 <= N1 else 0.0)
    logQ = psi[N2] - psi[N1]
    margin = logPi - (logQ + math.log(2))  # Q + 1 <= 2Q
    worst = min(worst, margin)
    if margin <= 1e-6: fails.append(N1)
print(f"ratio {r}: N1 in [100,{Nmax}] with log Pi <= log(2Q): {len(fails)}; last few {fails[-5:]}; min margin {worst:.2f}")
