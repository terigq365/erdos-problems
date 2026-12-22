# Erdős 385: the second-order term (Theorem D and Conjecture E)

Authors: Vemir Michael Ambartsoumean (@terigq365), with Claude.

Let F(n) = max{m + minFac(m) : m < n composite}, and define the **deficit** d(n) = √n − (F(n) − n).
Trivially d(n) > 0. Theorem C (`theoremC_sqrt_almost_all.md`) gives d(n) = o(√n) for almost all n.
This file asks how big d(n) really is.

**Prior work** (checked 2026-12-22): the erdosproblems.com/385 forum has only computational posts. Those show
F(n) > n up to about 10^12 apart from known exceptions, with min F(n) − n ≈ 0.9√n near 10^12.
Tao's 2024 post and its comments discuss only first-order questions. We found no statement about the deficit's size.

## Theorem D (lower bound for the deficit) [paper proof, unrefereed; elementary plus a standard sieve bound]

There is an absolute C such that for every fixed u ∈ (0, 1],

  limsup_{x→∞} (1/x)·#{n ≤ x : d(n) ≤ u·n^{1/4} log n} ≤ C u².

So, for every ψ(n) → ∞, F(n) ≤ n + √n − n^{1/4}(log n)/ψ(n) for almost all n. Together with Theorem C,

  n + √n − o(√n) ≤ F(n) ≤ n + √n − n^{1/4−o(1)} for almost all n.

*Proof.* Let n ∈ (X, 2X], with X large, L = log X and E = u(2X)^{1/4}log(2X), so E ≥ u n^{1/4}log n and E ≤ √n/2.
Suppose d(n) ≤ E, i.e. F(n) ≥ n + √n − E. The maximum is attained, say at a composite m < n with p = minFac(m).

1. p ≤ √m < √n, so n − m ≤ E + p − √n < E, and p ≥ √n − E + (n − m) ≥ √n − E.
2. Every prime factor of m/p is ≥ p, and m/p < n/p ≤ n/(√n − E) < p² for large n. So q := m/p is prime, with q ≥ p.
3. q ≤ n/(√n − E) ≤ √n + 2E, because 1/(1−y) ≤ 1 + 2y for y ≤ 1/2. So 0 ≤ q − p ≤ 3E.
4. n ∈ (pq, pq + E], so each pair (p, q) accounts for at most E values of n.

Hence #{n ∈ (X, 2X] : d(n) ≤ E} ≤ E · Σ_{0≤h≤3E} #{p ≤ √(2X) : p and p + h both prime}.
- h = 0 contributes ≤ π(√(2X)) ≪ √X/L.
- Odd h contribute ≤ 1 each, via p = 2 only.
- Even h ≥ 2 contribute ≪ 𝔖(h)√X/L² by the Selberg upper-bound sieve (Halberstam–Richert, *Sieve Methods*, Thm 3.11),
  and Σ_{h≤H} 𝔖(h) ≪ H (Gallagher 1976; Montgomery–Vaughan).

So the count is ≪ E√X/L + E² + E²√X/L² ≪ u²X + uX^{3/4}. Summing over dyadic X proves the theorem. ∎

*Elementary version.* Counting all integer pairs (p, q) instead of prime pairs gives
#{n ≤ x : d(n) ≤ n^{1/4}/ψ(n)} = o(x) with no sieve at all. **This version is now Lean-checked**: `density_zero_deficit` in `TheoremD.lean` (any g → 0; standard axioms only).

## Conjecture E (limit law) [conjecture, strong numerical support]

  d(n)/(n^{1/4} log n) has a limiting distribution along the integers, namely P(> u) = e^{−2u²}, a Rayleigh law.

*Heuristic.* Write p = √n − a and q = √n + b. Then d(n) = min(a + r) over prime pairs (p, q), where r = n − pq > 0.
Primes near √n have density 2/log n. For a given p, the chance that some prime q makes r ≤ t is about
(t/√n)(2/log n). So the expected number of pairs with a + r ≤ D is
λ(D) = ∫_0^D (2/log n)²(D − a)/√n da = 2D²/(√n log²n). With D = u n^{1/4} log n this is λ = 2u².
Poisson statistics then give P(d(n) > D) ≈ e^{−2u²}.
Theorem D proves the matching upper bound P(U ≤ u) ≪ u², the small-u behaviour of the law, up to a constant.

*Numerics* (a full sieve to 10^8; scripts `scripts/deficit.py`, `scripts/rayleigh.py`). The table gives P(U > u):

| u   | Rayleigh e^{−2u²} | n ∈ [10^6, 10^7) | n ∈ [10^7, 10^8) |
|-----|------|--------|--------|
| 0.1 | 0.9802 | 0.9798 | 0.9795 |
| 0.2 | 0.9231 | 0.9224 | 0.9208 |
| 0.3 | 0.8353 | 0.8323 | 0.8295 |
| 0.5 | 0.6065 | 0.5897 | 0.5906 |
| 0.7 | 0.3753 | 0.3426 | 0.3507 |
| 1.0 | 0.1353 | 0.0987 | 0.1109 |
| 1.3 | 0.0340 | 0.0151 | 0.0213 |

The median of U is 0.558, 0.569 and 0.572 on [10^5,10^6), [10^6,10^7) and [10^7,10^8), against a model value of 0.589.
The upper tail is lighter than the model but moving toward it. Lower-order effects plausibly account for this:
log p versus log √n, and the edge constraints.

## The open direction: upper bounds for d(n)

Proving d(n) ≤ n^{1/4+ε} for almost all n means finding pq in (n − H, n) with p and q both in windows of length
D ≈ n^{1/4+ε} around √n. Two obstacles:
- **Lattice structure.** When D < n^{1/4}, these products cluster: pq = n + √n(b − a) − ab lies within ab ≤ D² of
  multiples of √n. The exponent 1/4 is exactly where the clusters start to overlap.
- **Analytic difficulty.** The Parseval method of Theorem C would need mean values of products of two short prime
  polynomials, of length n^{1/4+ε} at height √n, over |t| ≤ n/H. These are short-interval, quadratic-phase
  exponential sums over primes, beyond the classical mean value theorem.

A second-moment argument with an upper-bound sieve on prime quadruples (p, q, p', q') with |pq − p'q'| < H
might give a positive proportion of n with d(n) ≪ n^{1/4} log n. This is not attempted here.
