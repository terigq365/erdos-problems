# Erdős 385 / 430: exceptions are o(π(x)). Draft, NOT yet checked line by line

> **Prior work:** Theorem A here is superseded by Gafni–Tao, arXiv:2508.06463 (2025), and Theorem B was already proved in Lean by Aafimalek (github.com/Aafimalek/erdos-385-almost-all, Nov 2026). Our proofs were found independently; we claim no priority.


F(n) = max{ m + p(m) : m < n composite }, with p(m) the least prime factor of m. Erdős 385(i) asks: is F(n) > n for all large n?
Erdős 430 is equivalent (Adenwalla). Tao (19 Aug 2024 blog) argues the full problem needs a parity-problem breakthrough.

## Known and trivial
- F(n) > n ⇔ some composite m = n − d (d ≥ 1) has p(m) > d.
- If n − 1 is composite, take d = 1. So every bad n (F(n) ≤ n) has n − 1 = p prime, and bad n number ≤ π(x).
- Data: there are 100 bad n with 5 ≤ n ≤ 2·10^6; the last is 267,680.

## Claim (target of this attack)
**Theorem A.** #{ p ≤ x prime : F(p+1) ≤ p+1 } = o(π(x)) as x → ∞.
So the bad n have relative density 0 even inside the only place they can live (n = prime + 1).

## Proof sketch
Let y = y(x) → ∞ slowly, say y = ⌊(1/2)·log log x⌋, and let P = ∏_{q ≤ y} q, so P ≤ e^{(1+o(1))y} ≤ (log x)^{1/2+o(1)}.
For a prime p > y set S(p) = #{ 2 ≤ d ≤ y : gcd(p+1−d, P) = 1 }.

1. **Sufficient condition.** If some d ≤ y has gcd(p+1−d, P) = 1 and m = p+1−d is composite, then p(m) > y ≥ d,
   so F(p+1) > p+1. So a bad p lies in B1 = {S(p) = 0} or in
   B2 = {some d ≤ y with p+1−d prime}.

2. **B2 is small.** For each fixed shift a = 1−d ≠ 0, the upper-bound sieve (Brun / Selberg) gives
   #{p ≤ x : p and p+a both prime} ≪ (x/log²x)·∏_{q | a, q>2}(1+1/q) ≪ (x/log²x)·log log(|a|+2).
   Summing over d ≤ y: |B2| ≪ y·(log log y)·x/log²x = o(π(x)).

3. **Reduction of B1 to reduced residues.** Whether S(p) = 0 depends only on r = p mod P, and r is a reduced
   residue mod P. By Siegel–Walfisz (P ≤ (log x)^{1/2+o(1)}), primes p ≤ x are equidistributed over the φ(P)
   reduced classes with error O(x·e^{−c√log x}) per class. Summed over the φ(P) ≤ P classes, that error is o(π(x)).
   So |B1| = π(x)·(β(y) + o(1)), where β(y) is the proportion of reduced residues r mod P for which every
   r+1−d (2 ≤ d ≤ y) has a common factor with P.

4. **β(y) → 0 (second moment over ALL residues).** Let X(t) = #{2 ≤ d ≤ y : gcd(t+1−d, P) = 1} for t uniform mod P.
   - E[X] = (y−1)·φ(P)/P ≍ y/log y.
   - E[X²] = Σ_{d,d'} ∏_{q≤y}(1 − ν_q(d−d')/q), with ν_q = 1 if q | d−d', else 2.
   - The standard computation (Hooley 1965; Montgomery–Vaughan 1986, reduced residues in short intervals) gives
     Var(X) ≪ E[X]·(log y)^{O(1)}.
   - Chebyshev: Pr_t[X = 0] ≤ Var/E[X]² ≪ (log y)^{O(1)}/y.
   - Conditioning on t being reduced (probability φ(P)/P ≍ 1/log y) loses at most a factor ≍ log y.
     So β(y) ≪ (log y)^{O(1)}/y → 0.
   - (For t reduced, X(t) is exactly S(p) when t = p mod P.)

5. Combining: |B1| + |B2| = o(π(x)). ∎

## Step 4 in full (self-contained; replaces the citation to Hooley / Montgomery–Vaughan)

Write k = d − 1 ∈ [1, y−1]. For t a reduced residue mod P, t − k is coprime to P iff t ≢ k (mod q) for every prime q ≤ y.
By the Chinese remainder theorem, if t is uniform over reduced residues mod P, then the components a_q = t mod q
(q ≤ y) are **independent**, each uniform on the q − 1 nonzero classes mod q. Say "q hits k" if a_q ≡ k (mod q).
Then β(y) = Pr[every k ∈ [1, y−1] is hit by some q ≤ y].

**Choice of a structured subset.** Let z = (log y)/3 and Q = ∏_{q≤z} q. Chebyshev gives log Q = θ(z) ≤ z·log 4 < 0.47·log y,
so Q ≤ y^{1/2} for large y. Let K = {k ∈ [1, y−1] : Q | k}, so |K| ≥ (y−1)/Q − 1 ≥ y^{1/2}/2.
For k ∈ K and q ≤ z we have k ≡ 0 (mod q), while a_q ≢ 0. So **no prime q ≤ z hits any k ∈ K**.

Let Y = #{k ∈ K : no prime q in (z, y] hits k}. If Y ≥ 1, some k is unhit by every q ≤ y, so β(y) ≤ Pr[Y = 0].

**First moment.** For k ∈ K, Pr[k unhit] = ∏_{z<q≤y, q∤k}(1 − 1/(q−1)) ≥ ∏_{z<q≤y}(1 − 1/(q−1)) =: π_0.
By Mertens, π_0 ≍ log z/log y. So E[Y] ≥ |K|·π_0 ≫ y^{1/2}·(log log y)/log y → ∞.

**Second moment.** Take k ≠ k' in K with Δ = k − k', so 0 < |Δ| < y. The events are independent across q, so compare factor by factor:
- q ∤ Δ, q ∤ kk': both unhit with probability 1 − 2/(q−1) ≤ (1 − 1/(q−1))², the product of the single probabilities.
- q ∤ Δ, q | k (so q ∤ k'): the factor is (1 − 1/(q−1)) = 1·(1 − 1/(q−1)). Exact product.
- q | Δ, q ∤ k: then a_q ≡ k ⇔ a_q ≡ k'. The factor is 1 − 1/(q−1) = (1 − 1/(q−1))²·(1 + 1/(q−2)).
- q | Δ, q | k: both always unhit. Exact product.

So Pr[k, k' both unhit] ≤ Pr[k unhit]·Pr[k' unhit]·∏_{q|Δ, q>z}(1 + 1/(q−2)).
Since |Δ| < y, Δ has fewer than log y/log z prime factors above z. So the last product is at most
(1 + 1/(z−2))^{log y/log z} ≤ exp(2·log y/(z·log z)) = exp(6/log z) =: 1 + ε_y, with ε_y → 0.

Hence E[Y²] ≤ E[Y] + (1 + ε_y)·E[Y]², i.e. Var(Y) ≤ E[Y] + ε_y·E[Y]². By Chebyshev's inequality,

  β(y) ≤ Pr[Y = 0] ≤ Var(Y)/E[Y]² ≤ 1/E[Y] + ε_y → 0 as y → ∞. ∎

(For k ∈ K the number p − k satisfies m = p − k > 1 and n − m = k + 1 = d ≤ y, so an unhit k with p − k composite
gives a composite m with p(m) > y ≥ d. That is the witness of step 1.)

## Theorem A: assembled
With y = ⌊(1/2)·log log x⌋, P ≤ e^{1.39y} ≤ (log x)^{0.7}:
- Bad primes ⊆ B1 ∪ B2 ∪ {p ≤ y}.
- |B2| ≪ y·log log y·x/log²x = o(π(x)) (upper-bound sieve for prime pairs p, p − k).
- |B1| = β(y)·π(x) + o(π(x)) (Siegel–Walfisz, moduli ≤ (log x)^{0.7}).
- β(y) → 0 (step 4).
So #{p ≤ x : F(p+1) ≤ p+1} = o(π(x)). Since every bad n has n − 1 prime, the bad n up to x number o(x/log x).
The external inputs are classical: Chebyshev, Mertens, Siegel–Walfisz, and the Brun/Selberg upper bound for prime pairs.

## Status, honestly
- Steps 1–3 are standard and, I believe, correct as stated.
- Step 4 now has a self-contained proof (section "Step 4 in full"). The trick of restricting to multiples of Q
  removes the small primes entirely, so no singular-series averaging is needed. It is consistent with the exact β(y) table.
- Overall: a complete paper proof, modulo the four classical theorems named above. It has not yet been reviewed by
  anyone else. Treat it as "proved by us, unrefereed".
- Novelty unknown. This is the natural "almost all" result, and experts may consider it folklore. It does NOT solve
  385 or 430; those need every large n, which Tao links to the parity problem.
- Not Lean-feasible: it needs Siegel–Walfisz and sieve upper bounds, which Mathlib lacks.

## Numerical check of step 4 (exact enumeration, scratchpad attack/beta.py)
| y | P | β(y) |
|---|---|---|
| 5 | 30 | 0.2500 |
| 7 | 210 | 0.0833 |
| 11 | 2310 | 0.0208 |
| 13 | 30030 | 0.0139 |
| 17 | 510510 | 0.0054 |
| 19 | 9699690 | 0.0033 |

β(y) falls fast, faster than the (log y)^{O(1)}/y the argument needs. A self-contained proof of step 4 needs the
average of the truncated singular series over differences Δ < y to be 1 + o(1) (Gallagher-type). Still to write out.

## Re-verification of Theorem A (2026-12-21, second pass)
Every step re-checked line by line: the four probability cases in step 4, the count of prime factors of Δ above z,
the Siegel–Walfisz range (P ≈ (log x)^{1/2}), uniformity of the prime-pair sieve in k ≤ y, and step 1 (m < n, composite,
minFac(m) > y ≥ d). No error found. Status unchanged: proved by us, unrefereed.

# Theorem B (almost-all version of 385(ii)): F(n) − n → ∞ on a density-one set
**Theorem B.** Let g(n) → ∞ with g(n) = o(log n), g increasing. Then F(n) − n ≥ g(n) for all n outside a set of
natural density 0.

**Proof.** Fix x, put y = g(x), z = (log y)/3, Q = ∏_{q≤z} q ≤ y^{1/2}, P = ∏_{q≤2y} q ≤ e^{2.1y} = x^{o(1)}.
For n ≤ x let K_n = {d ∈ [1, y] : d ≡ n − 1 (mod Q)}, so |K_n| ≥ y/Q − 1 ≥ y^{1/2}/2, and n − d ≡ 1 (mod q) for every q ≤ z.
1. If some d ∈ K_n has gcd(n − d, P) = 1 and m = n − d is composite, then minFac(m) > 2y ≥ d + y, so F(n) ≥ m + minFac(m) > n + y.
2. Primes: #{n ≤ x : n − d prime for some d ≤ y} ≤ y·π(x) ≪ y·x/log x = o(x). (Chebyshev only.)
3. Rough survivor: the condition depends only on n mod P. Its density over n ≤ x equals the residue proportion, up to
   an error P/x = o(1). For n uniform mod P, the a_q = n mod q (z < q ≤ 2y) are independent of n mod Q and uniform on all q classes.
   Let Y = #{d ∈ K_n : q ∤ n − d for all z < q ≤ 2y}.
   - E[Y] = |K_n|·∏_{z<q≤2y}(1 − 1/q) ≫ y^{1/2}·log z/log y → ∞ (Mertens).
   - For d ≠ d' with Δ = d − d': if q ∤ Δ, the joint factor is 1 − 2/q ≤ (1 − 1/q)²;
     if q | Δ, it is (1 − 1/q)²·(1 + 1/(q−1)). Δ < y has at most log y/log z prime factors above z, so
     Pr[both] ≤ Pr·Pr·(1 + ε_y) with ε_y → 0.
   - Chebyshev: Pr[Y = 0] ≤ 1/E[Y] + ε_y → 0.
So all but o(x) of n ≤ x have F(n) − n > y = g(x) ≥ g(n). ∎
Inputs: CRT, Chebyshev's π(x) ≪ x/log x, Mertens. **No Siegel–Walfisz and no sieve needed.** Plausibly Lean-formalizable.

Numerics (attack/gamma.py: proportion of residues mod ∏_{q≤2y} q with no rough number in a window of length y):
y = 4: 0.229, 6: 0.104, 8: 0.073, 10: 0.057, decreasing as the proof predicts. Direct data to 2·10^6:
F(n) − n < log n for only 0.05% of n ≥ 1000.

Status: proved by us, unrefereed, novelty unknown (likely folklore). Still NOT 385 itself: that needs EVERY large n.

## Prior work (checked 2026-12-21: erdosproblems.com/385, its forum thread, and the comments on Tao's post)
- **Known, not ours:** the exceptions F(n) ≤ n are OEIS A322293 (Michel Marcus and Robert Israel, 2018): 100 values beyond
  n ≤ 4, the largest 267,680. Others have searched to 10^11 (Leandre Jack, Sep 2026) and to 1.0011·10^12 (Aleksanndr_NFA,
  Sep 2026) and found no new ones. Our search to 2·10^6 only reproduces this.
- **Known, not ours:** every bad n is q + 1 with q prime, so the bad n have density zero (commenter "CKS" on Tao's post, Aug 2024).
- **Known as a sketch:** Tao (comment, 19 Aug 2024) says the zero-density version is "well within reach". Huxley/Guth–Maynard
  technology should give F(n) = n + n^{1/2−o(1)} for almost all n. That is far stronger than our Theorem B, but it is a sketch,
  not a written proof.
- **Not found in the record:** Theorem A (almost all *primes* p have F(p+1) > p+1) and an *elementary* proof of Theorem B.
  Experts would likely regard both as within reach of standard methods. Their value is modest: a rigorous statement, and for B,
  an elementary, Lean-formalizable proof.
