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

## Theorem F (the exponent 1/4 is sharp on a positive-density set) [paper proof, unrefereed]

**Theorem F.** For every ε > 0, the set {n : d(n) ≤ n^{1/4+ε}} has positive lower density.

Together with Theorem D (d(n) ≥ n^{1/4−ε} for almost all n), this shows that 1/4 is the right exponent:
the deficit is never much below n^{1/4} for typical n, and it is at most n^{1/4+ε} for a positive proportion of n.

### Setup
Fix ε ∈ (0, 1/100) and a large X. Put L = log X.
- **Windows.** Choose integers x ∈ [√X, √(2X)] and let A = x^{1/2+ε}, H = x^{ε}A and K = 4Ax.
  The window is W(x) = [x², x² + K]. For n ∈ W(x), x ≤ √n ≤ x + 2A.
- **Prime ranges.** 𝒫(x) = primes in (x − 2A, x − A]. Z(n) = #{(p, q) : p ∈ 𝒫(x), q prime, n − H < pq < n}.
- **Small deficit.** If Z(n) ≥ 1, then F(n) ≥ pq + p (minFac(pq) = p, since q > x > p). So
  d(n) ≤ (√n − p) + (n − pq) ≤ 4A + H ≤ 5x^{1/2+2ε} ≤ 5n^{1/4+ε}.

### Good windows
Call x *good* if (x − 2A, x − A] and J(x) := [x + 2.5A, x + 3.5A] each contain ≥ A/(2 log x) primes.
By Huxley's theorem (the PNT holds in almost all intervals [y, y + y^{1/6+δ}]; here A = x^{1/2+ε}),
all but o(√X) integers x in the range are good. Pick good x_j in disjoint blocks of length 8A. All but o(#blocks)
blocks contain a good x_j, and the windows W(x_j) are then disjoint. So it suffices to show #{n ∈ W(x) : Z(n) ≥ 1} ≫_ε K
for every good x. By Paley–Zygmund this count is ≥ (Σ_n Z)²/Σ_n Z², with sums over n ∈ W(x).

### First moment
If p ∈ 𝒫(x) and q ∈ J(x), then pq ∈ [x² + H, x² + K − H]: this uses A²/x = x^{2ε} = o(A) and H/x = o(A).
So all n ∈ (pq, pq + H) lie in W(x), and Σ_n Z ≥ H·π(𝒫)·π(J) ≫ H A²/L².

### Second moment
Σ_n Z(n)² ≤ H·#{pairs} + H·Q, where Q counts ordered pairs (p,q) ≠ (p',q') with |pq − p'q'| < H and both products
in [x² − H, x² + K].
- Equal p is impossible: |p(q − q')| ≥ p > H.
- By Brun–Titchmarsh, #{pairs} ≪ A²/L², so H·#{pairs} ≪ HA²/L². This is o((Σ Z)²/K), because AH/(xL²) = x^{3ε}/L² → ∞.

It remains to show **Q ≪_ε A³H/(xL⁴)**. Then Σ Z² ≪_ε (HA²/L²)²/K and the ratio is ≫_ε K.

*Linear structure.* Write p = x − a, q = x + a + s, p' = x − a', q' = x + a' + s − k, where a, a' ∈ [A, 2A),
s ∈ [−A, 6A] and k ∈ ℤ (both products in [x² − H, x² + K] force s into this range). Then pq − p'q' = xk − a(a + s) + a'(a' + s − k) =: G_k(a, a', s).
Since |a(a+s)|, |a'(a'+s−k)| ≤ 20A² (for |k| ≤ A), the condition |G_k| < H forces |k| ≤ 50A²/x = 50x^{2ε}.
So Q = Σ_{|k| ≤ 50x^{2ε}} Q_k, where Q_k counts (a, a', s) ∈ R_k := {box, |G_k| < H}
at which the four linear forms
  f₁ = x − a, f₂ = x − a', f₃ = x + a + s, f₄ = x + a' + s − k
are all prime. They satisfy f₄ = f₁ + f₃ − f₂ − k.

*Sieve.* Apply the Selberg upper-bound sieve of dimension 4 (Halberstam–Richert, *Sieve Methods*, Thm 5.1 / §5.3)
to the set of v = (a, a', s) ∈ R_k ∩ ℤ³, sifting the product f₁f₂f₃f₄ by primes p < z := x^{ε/4}.
- **Local densities.** Since (f₁, f₂, f₃) ↔ (a, a', s) is a bijection mod p, the proportion of v mod p with all fᵢ ≢ 0
  equals #{(f₁,f₂,f₃) ∈ (𝔽_p^×)³ : f₁ + f₃ − f₂ ≢ k}/p³. This depends only on whether p | k. Counting gives proportion 1 − 4/p + 6/p² − 3/p³ if p | k and
  1 − 4/p + 5/p² + O(p⁻³) if p ∤ k, so the two cases differ by O(1/p²).
  Hence V(z) = ∏_{p<z}(1 − g(p)) ≪ 𝔖(k)(log z)^{−4} ≪_ε 𝔖(k)L^{−4}, with 𝔖(k) ≪ ∏_{p|k}(1 + O(1/p²)) ≪ 1 uniformly in k (k = 0 included).
  For p = 2 the count is zero when k is odd.
- **Remainders.** On each line parallel to an axis, G_k is quadratic, so R_k meets it in ≤ 3 intervals.
  R_k lies in a box with all 2-dimensional projections ≪ A². By Davenport's lemma, each residue class v ≡ v₀ (mod d)
  contains vol(R_k)/d³ + O(A²/d² + 1) points. The number of classes with d | ∏fᵢ is ≤ 4^{ω(d)}d².
  So |r_d| ≪ 4^{ω(d)}(A² + d²), and Σ_{d<z²} 3^{ω(d)}|r_d| ≪ z²(log z)^{11}A² ≪ x^{ε/2}L^{11}A².
- **Per slice.** Q_k ≪_ε 𝔖(k)vol(R_k)L^{−4} + x^{ε/2}L^{11}A².

*Summing over k.* The remainders total ≪ x^{2ε}·x^{ε/2}L^{11}A² = x^{5ε/2}L^{11}A². This is o(A³H/(xL⁴)) = o(x^{3ε}A²L^{−4}).
For the main terms, write vol(R_k) = ∫∫_{[A,2A)²} μ_k(a, a') da da', where μ_k is the measure of admissible s.
G_k is linear in s with slope a' − a, so μ_k ≤ min(7A, 2H/|a − a'|).
As k changes by 1, G_k moves by about x, while over s ∈ [−A, 6A] it moves by only 7A|a − a'|.
So for fixed (a, a'), μ_k ≠ 0 only for k in an interval I(a,a') of length ≤ 2 + 7A|a − a'|/(x − 2A).
Since 𝔖(k) ≪ 1,
  Σ_k 𝔖(k)vol(R_k) ≪ ∫∫ (A|a−a'|/x + 1)·min(A, H/|a−a'|) da da' ≪ A³H/x + AH·L ≪ A³H/x,
using A² = x^{1+2ε} ≫ xL. (Lattice points on the diagonal a = a', k = 0 are the pairs themselves.
They lie inside R₀ and are covered by the same bound.) Hence Q ≪_ε A³H/(xL⁴), as required. ∎

### Remarks
- **Where it stops.** With A = x^{1/2}(log x)^{B}, the slices R_k are only polylog thick. Then the sieve level, and with it
  the saving, collapses to (log log x)^{−4}. So deficit ≤ n^{1/4}(log n)^{O(1)} on a positive proportion is *not* proved,
  although the data (Conjecture E) say it holds for almost all n.
- **Why A < n^{1/4} fails structurally.** If A² < x, the products pq = x² + xs − a(a+s) cluster within A² of the points
  x² + xs. Most n then have no such product nearby. This is the same phenomenon that drives Theorem D.

### Audit (self-check, 2026-12-22)
- Each step was re-derived: window disjointness (x_{j+1}² − x_j² ≥ 16Ax_j > K), the first-moment containment, the
  Paley–Zygmund comparison (needs xL² ≪ AH = x^{1+3ε}), the Davenport remainders, and both local-density cases.
- Huxley's almost-all short-interval PNT (intervals y^{1/6+δ}) is more than enough for intervals of length x^{1/2+ε}.
- Literature: no prior result of this type was found on the problem page or forum thread for Erdős 385
  (forum checked 2026-12). Label: paper proof, unrefereed.

## Theorem F′ (the order n^{1/4} log n is attained on a positive proportion) [paper proof, unrefereed]

**Theorem F′.** There is an absolute constant U such that {n : d(n) ≤ U·n^{1/4} log n} has positive lower density.

With Theorem D (sharp form: #{n ≤ x : d(n) ≤ u·n^{1/4} log n} ≪ u²x), this pins down the true size of the deficit
on a positive proportion of n: it is ≍ n^{1/4} log n. That is exactly the scale of Conjecture E.

### Changes from the proof of Theorem F
Take A = √x·L and H = √x·L, so 4A + H ≪ n^{1/4} log n. The windows, good x (Huxley), first moment and
Paley–Zygmund steps are unchanged. The diagonal condition xL² ≪ AH now holds with ≍, which still gives a positive
proportion. Only the bound **Q ≪ A³H/(xL⁴)** needs a new proof, because the sieve level must now be a power of x.

**Hyperbola coordinates.** Put b = x − a' (so p' = b), u = a − a' and w = a + a' + s. This is a unimodular change of
variables. The four primes become
  p = b − u, p' = b, q = b + w, q' = b − u + w − k,
and the closeness condition becomes |kb − uw| < H, with w ∈ [A, 10A] and |k| ≤ 20L².
- **k = 0:** |u| < H/w ≤ 1, so u = 0. Those are the diagonal pairs, which are excluded.
- **k ≠ 0:** |u| ≥ x/(20A) = A/(20L²).

**Sieve with smooth weights.** For each fixed k ≠ 0, apply the 4-dimensional Selberg upper-bound sieve, at level
D = z² = x^{1/9}, to the weight
  Φ(b,u,w) = ω₁(b)·ω₂(x − b + u)·ω₃(w)·φ((uw − kb)/H) ≥ 1_{region}.
Here the ω's are smooth majorants of the box conditions at scale A, and φ is a smooth majorant of 1_{[−1,1]}
supported in [−2,2]. The local densities are as in Theorem F (𝔖(k) ≪ 1), and V(z) ≍ L⁻⁴.

**Remainders via Poisson + van der Corput.** Fix d ≤ D, a class (c₁, c₂) of (u, w) mod d, and b.
- Poisson summation in w gives
  Σ_{w≡c₂} Φ = (1/d) Σ_h Φ̂(h/d) e(hc₂/d), with Φ̂(ξ) = (H/u)·e(−ξkb/u)·I_u(ξ).
  Here I_u is smooth in u and negligible once |ξ| > u·x^{ε}/H. So only |h| ≤ H′ := d·x^{ε} matter.
- **h = 0** gives the main term (1/d²)∫∫Φ, up to an Euler–Maclaurin error ≪ L²/d.
- **h ≠ 0:** write u = c₁ + dt, with t ≤ T = A/d. The phase is g(t) = hkb/(d(c₁+dt)), and g'' ≍ hλ with
  λ = kb·d/u³ ∈ [d/A, dL⁶/A]. Van der Corput's second-derivative test, with partial summation for the smooth
  amplitude H/u ≤ 20L²H/A, gives
  Σ_{0<|h|≤H′} |…| ≪ x^{ε}(H/(dA))·[T(H′λ)^{1/2}H′ + (λ)^{−1/2}H′^{1/2}] ≪ x^{2ε}(A/H^{1/2} + H^{1/2}/d).
- **Totals.** Sum over b ≡ c₃ (≪ A/d values), over the ≪ 12^{ω(d)}d² classes in which d | ∏fᵢ, and over d ≤ D:
  Σ_d |r_d| ≪ x^{3ε}·D²·A^{3/2} = x^{3ε}·x^{2/9}·x^{3/4}L^{3/2},
  which is o(AH/L⁴) = o(xL^{−2}). The main term per k is ≪ AH/L⁴. Summing over the ≤ 40L² values of k
  gives Q ≪ L²·AH/L⁴ = A³H/(xL⁴), as required. ∎

### Audit (self-check, 2026-12-22)
- The change of variables is unimodular: a' = x − b, a = a' + u, s = w − a − a'.
- Lower bound w ≥ A: s ≥ −A and a + a' ≥ 2A. Hence u ≠ 0 forces k ≠ 0, and |u| ≥ |kb|/(10A) − H/A.
- Van der Corput requires g'' ≍ hλ on each dyadic u-range. Dyadic splitting costs one log.
  The ratio of λ's across the u-range is L⁶, absorbed into x^{ε}.
- The Fourier truncation |h| ≤ d·x^{ε}: I_u(ξ) is an integral over y ∈ [−2,2] of a smooth function times e(−ξHy/u),
  whose integrand has bounded y-derivatives: w moves by only 4H/u ≤ 80L² over y ∈ [−2,2], while ω₂ and ω₃
  vary at scale A. Hence I_u(ξ) ≪_N (1 + |ξ|H/u)^{−N}.
- Van der Corput, term by term: amplitude (1/d)(H/u) ≤ 20L²H/(dA), times T·λ^{1/2}H′^{3/2} + λ^{−1/2}H′^{1/2}.
  With T = A/d, λ ≤ dL⁶/A and H′ = d·x^{ε}, this gives H·A^{−1/2}x^{2ε} + H·A^{−1/2}x^{2ε}/d, as stated (A = H).
- The exponents leave a power to spare: D²A^{3/2} = x^{2/9}·x^{3/4+o(1)} = x^{35/36+o(1)}, versus AH/L⁴ = x^{1−o(1)}.
- **Not proved:** almost all n (Conjecture E predicts d(n) ≍ n^{1/4} log n for almost all n, with Rayleigh law).
  The second-moment method only gives a positive proportion.
