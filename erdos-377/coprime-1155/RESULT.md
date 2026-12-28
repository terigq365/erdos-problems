# C(2n,n) coprime to 3·5·7·11: no new n up to 10^100000

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 28 Dec 2026.

## Result [computer-verified]

The only n with 2 ≤ n ≤ 10^100000 such that C(2n,n) is coprime to 1155 = 3·5·7·11 is n = 3160.

Corollaries, in the same range:
- g(n), the least odd prime factor of C(2n,n) (OEIS A129488), is at most 11 for every n except n = 3160, where g(3160) = 13.
- So if a(5) of OEIS A129489 exists, it exceeds 10^100000. OEIS states a(5) > 13^12.

## Prior work
- The previous search bound was 10^10000: OEIS A151750, and Pomerance, *Divisors of the middle binomial coefficient*, Amer. Math. Monthly 112 (2015).
  This run raises it to 10^100000. Graham conjectured that 3160 is the last such n (OEIS A030979 comments).
- Finiteness is the k = 4 case of the finiteness part of Conjecture 1.4 in H. Yu, arXiv:2004.05924, and is open.
  Erdős, Graham, Ruzsa and Straus (Math. Comp. 29, 1975) say it is not known whether g(n) is bounded.

## Why this matters for Erdős 377
If 377 holds, with f(n) ≤ C for all n, then g(n) is bounded. Otherwise n is free for every odd prime p ≤ K, so
f(n) ≥ Σ_{3≤p≤K} 1/p, which exceeds C once K is large. So a proof of 377 must also prove that g(n) is bounded.
This computation is evidence for that, not a proof.

## Method
`search.py` (MIT licence). By Kummer's theorem, p ∤ C(2n,n) iff every base-p digit of n is ≤ (p−1)/2.
`nextfree(lo, p)` returns the least m ≥ lo with that property. Iterating it over the primes until a fixed point
gives the least common solution ≥ n, and no solution is skipped. Every hit is re-checked directly.

Checks:
- For F = {3,5,7} up to 10^6, the script agrees with brute force.
- For F = {3,5,7} up to 10^100, it finds 14,272 values n ≥ 2. This matches the complete b-file of OEIS A030979
  (14,274 terms including 0 and 1; J. Croom, C. E. Thompson, M. Alekseyev).

Run log for F = {3,5,7,11}, using Python 3 and gmpy2 on a laptop:

| bound | hits | nextfree calls | time |
|---|---|---|---|
| 10^1000 | [3160] | 19,453 | 0.4 s |
| 10^10000 | [3160] | 189,202 | 45 s |
| 10^30000 | [3160] | 565,987 | 6.7 min |
| 10^100000 | [3160] | 1,889,044 | 74 min |

Reproduce: `python3 search.py 100000 3 5 7 11`.

## Observation (not a proof)
The cost is about 19 nextfree calls per decimal digit. Along the way there are near-misses: near 10^967 there is an n whose
top 29 decimal digits are allowed in all four bases at once. So no argument that uses a bounded number of leading digits can prove finiteness.
