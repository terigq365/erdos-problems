# Erdős 377: primes not dividing C(2n, n) have reciprocal sum o(log log n)

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 2026-12-26.
Status: **[paper proof, unrefereed]**. This does **not** solve Erdős 377, which asks whether f(n) is bounded. It settles
the weaker statement that Erdős, Graham, Ruzsa and Straus said they had "no doubt" about.

> **Superseded (2026-12-27).** We missed earlier work in our first searches. R. Mori (Zenodo doi:10.5281/zenodo.24242760, v2 15 Nov 2026) proved f(n) = o(log log n) and f(n) ≤ 5 log log log n + O(1). ElonSG (15 Dec 2026) showed that the primes above log n contribute O(1). J. Lopez (github.com/Javilop/erdos-377-prime-windows, 23 Dec 2026) proved stronger results, including an O_ε(X^ε) exceptional set. Our results below were found independently, but they are not new. Theorem 5 and the barrier remark have not been checked against these sources.

## Statement
Let f(n) = Σ_{p ≤ n, p ∤ C(2n,n)} 1/p.

**Theorem.** f(n) = o(log log n). Equivalently, Σ_{p ≤ n, p | C(2n,n)} 1/p = (1 − o(1)) log log n.

**Prior work.**
- Erdős–Graham–Ruzsa–Straus (Math. Comp. 29 (1975) 83–92) proved f(n) ≤ c log log n for some c < 1, and f(n) → γ₀ = Σ_{k≥2} log k / 2^k for almost all n.
- T. Tao (erdosproblems.com/forum/thread/377, 29 Aug 2025) wrote that this statement "looks doable with current technology". His sketch uses the top base-p digits and prime number theorems in short intervals.
- We use the same top-digit idea. The tools are different: a Selberg upper-bound sieve, which needs only sums over all integers m (no sums over primes), and van der Corput's derivative tests. A single digit already varies too fast for prime counts in short intervals to control, so the sieve is what makes many digits usable.
- We found no proof of this statement elsewhere. Searched 2026-12-26: erdosproblems.com (0 proof claims, no recent developments), arXiv, the web. A lean4human repository (Dec 2026) states the question as open.

## Tools (all standard)
1. **Kummer.** For odd p, p ∤ C(2n,n) iff every base-p digit of n is ≤ (p−1)/2. If so, then for every j ≥ 1,
   {n/p^j} = (d_{j−1} + {n/p^{j−1}})/p < ((p−1)/2 + 1)/p = 1/2 + 1/(2p).
   Here d_{j−1} is the digit of p^{j−1}. Also 2 | C(2n,n) for n ≥ 1.
2. **Mertens with PNT error.** Σ_{p ≤ x} 1/p = log log x + B + O(exp(−c√log x)).
3. **Beurling–Selberg majorant** (Montgomery, *Ten Lectures*, ch. 1; Vaaler 1985). For an arc I ⊂ ℝ/ℤ of length β and
   M ≥ 1, there is a real trigonometric polynomial S of degree ≤ M with S ≥ 1_I and ∫S = β + 1/(M+1).
4. **Selberg's upper-bound sieve** (Halberstam–Richert, *Sieve Methods*, ch. 3).
   - For z ≥ 2 there are real λ_d (d ≤ z squarefree) with λ₁ = 1, |λ_d| ≤ 1, and
     Σ_{d₁,d₂ ≤ z} λ_{d₁}λ_{d₂}/[d₁,d₂] = 1/G(z), where G(z) = Σ_{d ≤ z} μ²(d)/φ(d) ≥ log z.
   - Sieving the weights a_m below needs only these λ_d, not the sieve theorem itself.
5. **van der Corput** (Titchmarsh, *Theory of the Riemann zeta-function*, Thm 5.13).
   - Let q ≥ 3, K = 2^{q−1}, and let I be an interval of length L.
   - Suppose λ ≤ |g^{(q)}| ≤ αλ on I, with g^{(q)} of constant sign.
   - Then Σ_{x∈I} e(g(x)) ≪_{q,α} L λ^{1/(2K−2)} + L^{1−2/K} λ^{−1/(2K−2)}.
   - **Uniform version.** Theorem 1 uses this with q fixed. Theorems 2, 3 and 3′ let q grow, and for them we use the explicit form of J. Arias de Reyna (*Explicit van der Corput's d-th derivative estimate*, arXiv:2407.02094, Corollary 25). For d ≥ 4, Y > d and D = 2^d, if 0 < λ ≤ g^{(d)} ≤ Λ on (X, X+Y], then
     |Y^{−1} Σ_{X<x≤X+Y} e(g(x))| ≤ C₄ max{(Λ/λ)^{4/D} λ^{1/(D−2)}, Y^{−4/D} λ^{−1/(D−2)}}, with C₄ ≤ 10.016 absolute.
     With d = q, D = 2K and Λ = αλ, this is the bound above with implied constant ≤ 10.016·α^{2/K}, uniform in q. (If g^{(q)} < 0, apply it to −g.)

## Proof
Fix η ∈ (0, 1). Choose the parameters as follows:
- ε = η/4 and ε₁ = η/16;
- M = 19, so that 1/2 + 2/(M+1) = 0.6;
- J ≥ 2 with 8·(0.6)^J ≤ η/2;
- K = 2J.

All constants below may depend on η, J and M. "n large" means n ≥ n₀(η).

**Splitting the primes.** Let k_max = ⌊(log n)^{1−ε}⌋ and I_k = (n^{1/(k+1)}, n^{1/k}]. Every odd prime p ≤ n lies in exactly one of three ranges.
- (a) p ≤ n^{1/(k_max+1)} ≤ y₀ := exp((log n)^ε). By (2), the mass Σ 1/p here is ≤ ε log log n + O(1).
- (b) p > n^{1/K}. By (2), the mass is ≤ log K + o(1).
- (c) p ∈ I_k for some K ≤ k ≤ k_max. For such p, log p ≥ log n/(k+1) ≥ ½(log n)^ε. So
  k ≤ (log n)^{1−ε} ≤ (2 log p)^{(1−ε)/ε}, which means k ≤ p^ρ for every fixed ρ > 0 once n is large.
  - We use ρ = δ/100, with δ from Lemma 2.

**Windows.** I_k has log-width log n/(k(k+1)) ≥ 1/k. Cut it into consecutive windows W = (P, P′] with
log(P′/P) ∈ [1/(2k), 1/k]. Then |W| ∈ [P/(2k), 2P/k].

For real m ∈ I_k, put y(m) = n/m^k ∈ [1, m). Call W **good** if y(P′) ≥ P^{ε₁}, and **bad** otherwise.

**Bad windows.**
- In a bad window every m satisfies y(m) ≤ y(P′)(P′/P)^k ≤ e·b_k^{ε₁}, where b_k = n^{1/k}.
- So the bad windows of I_k lie in (c_k, b_k], with log b_k − log c_k = (1 + ε₁ log b_k)/k.
- By (2) their prime mass is −log(1 − x) + o(1/log n), with x = (1 + ε₁ log b_k)/(k log b_k) = ε₁/k + 1/log n ≤ ½.
- Since −log(1 − x) ≤ 2x, this is ≤ 2ε₁/k + 2/log n + o(1/log n).
- Summing over k ≤ (log n)^{1−ε} gives ≤ 2ε₁ log log n + O(1).

**Good windows.** Fix a good window W = (P, P′] ⊂ I_k. Put s_i = k + 1 − i for 1 ≤ i ≤ J. Since k ≥ 2J, s_i ∈ [k/2, k].
For m ∈ W, let

  c(m) = ({n/m^{s_1}}, …, {n/m^{s_J}}) ∈ (ℝ/ℤ)^J.

By (1), every prime p ∈ W with p ∤ C(2n,n) has c(p) ∈ [0, β]^J, where β = 1/2 + 1/(2P).

Let S be the majorant (3) for [0, β] with degree M, and put ψ(x) = Π_i S(x_i). Then:
- ψ ≥ 1_{[0,β]^J} ≥ 0;
- ψ̂(0) = (β + 1/(M+1))^J ≤ (0.6)^J;
- |ψ̂(h)| ≤ ψ̂(0) ≤ 1;
- ψ̂(h) = 0 unless h ∈ [−M, M]^J.

Take z = P^{1/4} and D = z² = P^{1/2}, with λ_d as in (4). Every prime p ∈ W exceeds z, so Σ_{d|p, d≤z} λ_d = 1. Hence

  #{p ∈ W : p ∤ C(2n,n)} ≤ Σ_{m ∈ W ∩ ℤ} ψ(c(m)) (Σ_{d|m, d≤z} λ_d)² = Σ_{d₁,d₂ ≤ z} λ_{d₁}λ_{d₂} A_{[d₁,d₂]},

where A_d = Σ_{m∈W, d|m} ψ(c(m)). Expanding ψ in its Fourier series,

  A_d = ψ̂(0)|W|/d + R_d, with |R_d| ≤ 1 + Σ_{0≠h∈[−M,M]^J} |S(h, d)|, and S(h, d) = Σ_{m′ ∈ W/d} e(Φ_h(d m′)),

where Φ_h(x) = Σ_i h_i n x^{−s_i}. (Here e(h·c(m)) = e(Φ_h(m)), since h has integer entries.)

**Lemma 2.** There are C, δ > 0, depending only on J, M and ε₁, such that for n large, every good W, every d ≤ D and every
0 ≠ h ∈ [−M, M]^J:

  |S(h, d)| ≤ C (|W|/d)^{1−δ}.

*Proof.*
- **Setup.** Let i* = max{i : h_i ≠ 0} (so i* ≥ 1), s = s_{i*}, g(x) = Φ_h(dx) on the interval W/d, and L = |W|/d.
  Then L ≥ P^{1/2}/(2k) ≥ P^{1/2−ρ}.
- **Dominant term.** With m = dx ∈ W and s^{(q)} = s(s+1)⋯(s+q−1),
  g^{(q)}(x) = (−1)^q d^q Σ_i h_i s_i^{(q)} n m^{−s_i−q}.
  - The i* term is the largest. A term with i < i* has s_i > s, so it is smaller by a factor
    ≤ M ((s_i+q)/s)^q m^{−(s_i−s)} ≤ M (J+q+1)^q / P.
  - So for n large, g^{(q)} has constant sign, and |g^{(q)}| lies between ½ and 3/2 times the i* term.
  - On W, m^{−s−q} varies by at most (P′/P)^{s+q} ≤ e^{2+q}.
  - Hence λ ≤ |g^{(q)}| ≤ αλ with α = 3e^{2+q} and λ = ½ |h_{i*}| s^{(q)} n d^q P′^{−s−q}.
- **Size of λ.**
  - Put T = |h_{i*}| n/P′^s. Since L ∈ [P/(2kd), 2P/(kd)], s ∈ [k/2, k] and s^{(q)}/s^q ∈ [1, (1+q)^q], we get
    λ ≍_q T L^{−q}.
  - Also n/P′^s = y(P′) P′^{i*−1} ≥ y(P′) ≥ P^{ε₁}, using goodness and i* ≥ 1.
  - And n/P′^s ≤ y(P′) P′^{J−1} ≤ P′^J. So L^{ε₁} ≤ T ≤ L^{2J+3}.
- **q = 3, when T ≤ L.** Here K = 4, and Tool 5 gives
  L (T L^{−3})^{1/6} + L^{1/2} (L³/T)^{1/6} ≤ L^{2/3} + L T^{−1/6} ≤ 2L^{1−ε₁/6}.
- **q ≥ 3, when L^{q−2} < T ≤ L^{q−1}.** Then 4 ≤ K ≤ 2^{2J+3}. The first term is
  ≤ L (L^{−1})^{1/(2K−2)} = L^{1−1/(2K−2)}. The second is
  ≤ L^{1−2/K+q/(2K−2)} T^{−1/(2K−2)} ≤ L^{1−2/K+2/(2K−2)} = L^{1−2/K+1/(K−1)}, and 1/(K−1) < 2/K for K > 2.
- **Conclusion.** Take δ = min(ε₁/6, 1/(2K_max−2), min over K of (2/K − 1/(K−1))) > 0, with K_max = 2^{2J+3}. ∎

**Counting in a good window.**
- Every squarefree d ≤ D is [d₁, d₂] for at most 3^{ω(d)} pairs. Also |λ_d| ≤ 1, and λ_{d₁}λ_{d₂}·|W|/[d₁,d₂] summed gives |W|/G(z) ≤ |W|/log z.
- So

  #{p ∈ W free} ≤ ψ̂(0)|W|/log z + Σ_{d ≤ D} 3^{ω(d)} (1 + C(2M+1)^J (|W|/d)^{1−δ}).

- The error is ≪ D (log D)² + |W|^{1−δ} D^δ (log D)³.
  - Since |W| ≥ P^{1−ρ} and D = P^{1/2}, this is ≤ |W| P^{−δ/4} for n large.
- With log z = ¼ log P, this gives

  Σ_{p ∈ W free} 1/p ≤ P^{−1} #{p ∈ W free} ≤ (|W|/(P log P)) · (4·(0.6)^J + P^{−δ/4} log P).

- **Comparing with an integral.** On W, x ≤ P e^{1/k} and log x ≤ log P + 1. So
  |W|/(P log P) ≤ (1 + 2/K) ∫_W dx/(x log x) for n large.
- The windows are disjoint and lie in [y₀, n]. Summing over all good windows,

  Σ_{good W} Σ_{p ∈ W free} 1/p ≤ (4·(0.6)^J + o(1)) (1 + 2/K) (log log n + O(1)).

**Total.**
f(n) ≤ ε log log n + 2ε₁ log log n + 8·(0.6)^J log log n + o(log log n) + O_η(1)
     ≤ (η/4 + η/8 + η/2 + o(1)) log log n + O_η(1) ≤ η log log n

for n large. Since η > 0 was arbitrary, f(n) = o(log log n). The equivalent form follows from Σ_{p≤n} 1/p = log log n + O(1). ∎

## Theorem 2 (quantitative): f(n) ≤ (6 + o(1)) log log log n

The same proof works with parameters that depend on X := log log n. It needs one more fact: the implied constants in tool 5 do not depend on q. J. Arias de Reyna (arXiv:2407.02094) proves an explicit d-th derivative test with constants bounded uniformly in d (A_d < 7.5, B_d < 5.8, C_d < 10.9) and shows that it implies Titchmarsh's Theorem 5.13. Its possible extra term L^{1−2/K} is harmless here. So the bound reads

  Σ e(g) ≤ C₀ (α^{2/K} L λ^{1/(2K−2)} + L^{1−2/K} λ^{−1/(2K−2)}) with C₀ absolute.

**Parameters.** M = 19, J = ⌈2 log X⌉, K = 2J, ε₁ = 1/X, and small-prime cutoff y₀ = exp(X⁶), i.e.
k_max = ⌊log n / X⁶⌋.

**Range by range.**
- **(a) p ≤ n^{1/(k_max+1)} ≤ exp(2X⁶).** By (2), the mass is ≤ log(2X⁶) + O(1) = 6 log X + O(1).
- **(b) p > n^{1/K}.** The mass is log K + o(1) = O(log log X).
- **(c) Middle primes.** Here log P ≥ log n/(k_max+1) ≥ X⁶/2, and log k ≤ X.
- **Bad windows.** As before, the mass is ≤ Σ_k (2ε₁/k + 2/log n) + o(1) ≤ 2ε₁(X + 1) + 2 + o(1) ≤ 5.
  - The Mertens error per k is O(exp(−c X³/2)), and there are ≤ log n = e^X values of k, so the total error is o(1).
- **Lemma 2, uniformly.**
  - The comparison constants between λ and T L^{−q} are at most (Cq)^q. They enter only through powers 1/(2K−2) with K = 2^{q−1}, so they contribute a bounded factor.
  - Likewise α^{2/K} = (3e^{2+q})^{2^{2−q}} is bounded.
  - Hence |S(h, d)| ≤ C₁ L^{1−δ} with C₁ absolute and δ = min(ε₁/6, 1/(2K_max)), K_max = 2^{2J+3}.
  - For K ≥ 3, the exponent 2/K − 1/(K−1) = (K−2)/(K(K−1)) is ≥ 1/(2K).
  - So δ ≥ min(1/(6X), 2^{−2J−4}) ≥ X^{−2.8}/16 for X large.
- **The requirement k ≤ P^ρ (ρ = δ/100).** We have log k ≤ X, while ρ log P ≥ X^{−2.8}·X⁶/3200 = X^{3.2}/3200. ✓
- **Sieve error.** It is ≪ 39^J |W| P^{−δ/4} (log P)³. Here 39^J ≤ X^{7.4}, log log P ≤ X and δ log P ≥ X^{3.2}/32, so the error is ≤ |W| P^{−δ/8}
  for n large. ✓
- **Good windows.** The mass is ≤ (4·(0.6)^J + o(1))(1 + 2/K)(X + O(1)). Since (0.6)^J ≤ X^{−2·0.51} = X^{−1.02}, this is ≤ 5X^{−0.02} + o(1) = o(1).

**Total.** f(n) ≤ 6 log X + O(log log X) = (6 + o(1)) log log log n. ∎

**Note.** With the parameters of Theorem 2, primes p ≤ exp((log log n)^{C}) are left over. Theorems 3 and 3′ below remove most of them by changing the parameters, so this is not a barrier for the method. Theorem 2 is kept for the record; Theorem 3 supersedes it, improving the constant 6 to 1.

## Remarks
- **The rate.** Theorem 2 gives f(n) ≤ (6+o(1)) log log log n. Erdős–Graham–Ruzsa–Straus had f(n) ≤ c log log n.
- **Why the full problem is harder.** Erdős 377 itself (f bounded) is decided by the primes p ≤ (log n)^{1+o(1)} (Theorem 3′). There, n has many base-p digits and the
  phases n/p^j are far larger than p, so these methods give nothing. Tao's comment makes the same point and compares it with #376.
- **Checks.** Every step of Theorem 1 uses one of the standard tools (1)–(5) in its stated form. Theorems 2, 3 and 3′ use the uniform form of Tool 5 (Arias de Reyna, Corollary 25). An independent referee pass (AI, 2026-12-27) rechecked the exponents in Lemma 2.

## Theorem 3 (reduction to p ≤ (log n)²) and Theorem 4 (exceptional set)

**Theorem 3.** There is an absolute constant C₀ such that, for all large n,

  f(n) ≤ Σ_{p ≤ (log n)², p ∤ C(2n,n)} 1/p + C₀.

So Erdős 377 is equivalent to the boundedness of the part of f(n) from primes p ≤ (log n)². Also
f(n) ≤ log log log n + O(1); this improves the constant 6 in Theorem 2 to 1.

**Theorem 4.** #{n ≤ x : f(n) > C₀} ≤ x^{1 − 0.2/log log x} for large x.

*Proof of Theorem 3.* We use the windows of the main proof, with three changes.
- **(i) Coordinates i = 2, …, J+1 only.** We use s_i = k+1−i and need J ≤ (k−2)/2.
  - Then for every nonzero frequency the dominant phase has size T ≥ n/P′^{k−1} = y(P′) P′ ≥ P.
  - No window is "bad", and the case T ≤ L disappears.
- **(ii) Sieve level D = |W|^{1/2} and z = |W|^{1/4}.** All primes down to n^{1/(k₁+1)} ≤ (log n)², with
  k₁ = ⌊log n/(2 log log n)⌋, are covered.
  - Every window there has |W| ≥ P/(2k) ≥ P^{1/2}, since P ≥ n^{1/(k₁+1)} = (log n)^{2−o(1)} and 2k ≤ 2 log n/log P ≤ (1+o(1)) log n/log log n. (Windows with k < 4 have J = 0 and lie in p > n^{1/4}, so they contribute only O(1).)
  - So L = |W|/d ≥ P^{1/4}, T ≤ M P′^{J+1} ≤ L^{4J+12}, and 1/log z ≤ 8/log P.
- **(iii) The digit count J = J(P) depends on the scale.**
  - Lemma 2 now gives the saving exponent δ_J = 2^{−4J−13}. Its constants are uniform in the derivative order (Arias de Reyna), and the factors α^{2/K} and (Cq)^{q/(2K−2)} are bounded.
  - The window count is

      #{p ∈ W free} ≤ 8·(0.6)^J |W|/log P + O(|W|^{1/2}(log P)² + 39^J |W|^{1−δ_J/2}(log P)³).

  - Take J(P) to be the largest J ≤ (k−2)/2 with 39^J P^{−δ_J/4}(log P)⁴ ≤ (0.6)^J.
  - For large P this forces J(P) ≥ (1/2.8) log(log P/(100 log log P)) − 5, unless the cap (k−2)/2 is reached first.
  - Hence Σ_{p∈W free} 1/p ≤ 10·(0.6)^{J(P)} |W|/(P log P).
- **Summing over windows.**
  - Where the cap (k−2)/2 applies, the total is ≤ Σ_k (1/k)·10·(0.6)^{(k−3)/2} = O(1).
  - Elsewhere, with u = log x, the total is ≤ (1+o(1)) ∫_{(2−o(1)) log log n}^{∞} 10·(0.6)^{J(e^u)} du/u ≪ ∫_{(2−o(1)) log log n}^∞ (u/log u)^{−0.18} du/u = o(1).
- **Conclusion.** Only the primes below (log n)² remain. By Mertens, they have total mass log log log n + O(1). ∎

*Proof of Theorem 4.*
- Take n ∈ (√x, x] with f(n) > C₀. By Theorem 3, n has all base-p digits < p/2 for some odd prime p ≤ (log x)².
- At most ((p+1)/2)^{⌊log x/log p⌋+1} ≤ p·x^{1−θ_p} integers n ≤ x have this property, where θ_p = log(2p/(p+1))/log p ≥ log(3/2)/log p.
- Summing over p ≤ (log x)² gives ≤ (log x)⁴ · x^{1 − 0.405/(2 log log x)}.
- Adding the n ≤ √x gives the bound. ∎

**What remains for 377, stated exactly.**
- We need Σ_{p ≤ (log n)², n free for p} 1/p = O(1) for every n.
- For these primes, the window of primes sharing one leading-digit structure holds fewer than P^{1/2} integers, and for p < log n it holds at most one. So the smooth leading-digit structure that the proof uses disappears.
- Boundedness would imply a finiteness statement: for some finite set S of odd primes, only finitely many n have all base-p digits < p/2 for every p ∈ S. That is, for some finite S, every large n has C(2n, n) divisible by a prime of S.
- This is a simultaneous digit-restriction problem in several bases. As far as we can tell it is open for every S with Σ_{p∈S} θ_p > 1 (θ_p as in Theorem 5). For two primes, finiteness fails (Erdős–Graham–Ruzsa–Straus).
- **Literature.** Pomerance ("Divisors of the middle binomial coefficient", Amer. Math. Monthly 2015) gives a heuristic: finitely many n should
  have C(2n,n) coprime to 3·5·7·11, since Σ_{p∈S} log(2p/(p+1))/log p > 1. He does not prove it. Even infinitude for 105 = 3·5·7
  (Graham's $1000 question) is open. Erdős–Graham–Ruzsa–Straus settled two primes, and Croot–Mousavi–Schmidt (arXiv:2201.11274)
  have results that are conditional on Schanuel's conjecture.
- **Barrier.** If f(n) ≤ C for all n, then for any finite S with Σ_{p∈S} 1/p > C, no n ≥ max S has C(2n,n) coprime to Π S.
  So a proof of 377 would settle a finiteness question of Pomerance's type that is currently open. Theorem 3 shows the converse
  direction is the whole difficulty: everything above (log n)² is unconditional.

## Theorem 5 (conditional): 377 follows from a digit-independence hypothesis

For a finite set S of odd primes, call n **S-free** if n has all base-p digits < p/2 for every p ∈ S. Equivalently,
C(2n, n) is coprime to Π S. Put θ_p = log(2p/(p+1))/log p ≥ 0.4/log p.

**Hypothesis (H).** For every dyadic P, every S ⊂ [P, 2P] with |S| ≤ 10 log P, and every N ≥ exp(√P),

  #{n ∈ (N/2, N] : n is S-free} ≤ N^{2 − Σ_{p∈S} θ_p} · exp(C|S| log P),

with an absolute C.

*Correction (2026-12-27).* An earlier version counted all n ≤ N. That version is false: every n < P/2 is S-free (n = 1, for example), while the right side tends to 0 once Σθ_p > 2. The proof below only ever used n ∈ (N/2, N].

Heuristically the count is about N^{1 − Σθ_p}, and (H) allows an extra factor N. Even so, (H) is **strong**: once Σθ_p > 2 + o(1) it says that no n ∈ (N/2, N] is S-free at all. That is a nonexistence statement of the strength of Pomerance's conjecture, which is open. For one prime the bound is trivial, since the count is ≤ p·N^{1−θ_p}.

**Theorem 5.** (H) implies Erdős 377: f(n) = O(1) for all n.

*Proof.*
- **Reduction.** By Theorem 3, f(n) ≤ C₀ + Σ_{p ≤ P₀} 1/p + Σ_{P dyadic, P₀ ≤ P ≤ (log n)²} |S_P(n)|/P, where S_P(n) is the set of primes in [P, 2P] for which n is free. So it suffices that |S_P(n)| < s_P := ⌈10 log P⌉ for all such P and all large n. Then the last sum is ≤ Σ_P 11 log P/P = O(1).
- **Counting.** Fix N and P ≤ (log N)². If n ∈ (N/2, N] has |S_P(n)| ≥ s_P, then n is S-free for some S ⊂ [P, 2P] with |S| = s_P.
  - For such S, Σ_{p∈S} θ_p ≥ 0.4 s_P/log(2P) ≥ 3.9 for large P. So (H) gives count ≤ N^{−1.9} e^{C s_P log P}.
  - There are at most (2P)^{s_P} = e^{O(log² P)} choices of S, and O(log log N) dyadic P.
  - Since log P ≤ 2 log log N, the total is ≤ N^{−1.9} e^{O((log log N)²)} < 1 for large N.
- **Conclusion.** No large n has |S_P(n)| ≥ s_P. ∎

**Where 377 stands, both directions.**
- **Upward.** 377 implies, for every finite S with Σ_{p∈S} 1/p > sup f, that no n ≥ max S is S-free. This includes finiteness statements of the type Pomerance conjectures for 3·5·7·11, which are open.
- **Downward.** (H) implies 377. (H) is a strong but heuristically plausible multi-base digit-independence bound for about 10 log P bases near P ≤ (log N)².
- **Summary.** 377 is a problem about the simultaneous digit structure of a single integer in many small bases. Theorems 3 and 3′ reduce it to the primes p ≤ (log n)^{1+η}.

**Why low digits cannot prove (H) (checked).**
- CRT on the lowest m_p digits uses moduli Π p^{m_p} ≤ N^{c}. That saves at most N^{−c·0.7/log P} in total, however many bases are used.
- Top digits only constrain log N modulo log p, and give O(1) bits per base.
- So (H) needs control of the *middle* digits of a single integer in several bases. That is the Furstenberg / Erdős-ternary type of problem.
- For two bases, Glasscock–Moreira–Richter (integer Furstenberg transversality) give dimension bounds. These are far from the needed exponent and do not extend to ~log P bases.

## Theorem 3′ (the method at its limit) and why it stops at p ≈ log n

**Theorem 3′.** For every fixed η > 0: f(n) = Σ_{p ≤ (log n)^{1+η}, p ∤ C(2n,n)} 1/p + O_η(1).

*Proof (changes to the proof of Theorem 3).*
- **Windows.** Let P = (log n)^c with c ≥ 1+η, and k = ⌊log n/log P⌋. Windows with log(P′/P) ∈ [1/(2k), 1/k] have
  |W| ≍ P/k ≍ P^{1−1/c} log P ≥ P^{η/(1+η)}.
- **Sieve.** Take z = |W|^{1/4} and D = |W|^{1/2}. The sieve main term is then ≤ (4(1+η)/η)·|W|/log P instead of 8|W|/log P.
- **Type I sums.** L = |W|/d ≥ |W|^{1/2}, and the top phase is P ≤ T ≤ M P′^{J+1} ≤ L^{A}, with A = 2(J+1)(1+η)/η + 2.
  - The q-th derivative test with q = A+1 gives the saving L^{−δ}, where δ = δ(J,η) > 0, with constants uniform in q by Tool 5.
- **Digit count.** Choose J = J(P) to be the largest J with P^{δ(J,η)·η/(2(1+η))} ≥ 65^J (log P)⁴. Then J(P) → ∞, as in Theorem 3. The free fraction per window is then O_η((0.6)^{J(P)}).
- **Summing.** Over windows this gives o(1), plus O_η(1) from the windows where J is capped. ∎

**Why the method stops here (heuristic, not a theorem).**
- For p < log n the window of primes with the same number of base-p digits has length P/k < 1.
- Equivalently, write u_p = log n/log p. Then the digit of n in base p at position k(p)−i (from the top) is a function of
  w_i(p) = exp(log p · {u_p}) · p^{i}.
- The fractional part {u_p} changes by |du_p/dp|·(gap) ≈ log n/(p log p) between consecutive primes (average gap log p). This exceeds 1, so k(p) changes at every prime, once p log p < log n.
- Below that point, there is no interval of two or more primes on which any digit of n is a smooth function of p. So exponential-sum
  methods of any kind (van der Corput, Vinogradov, decoupling) have nothing to act on.
- **One-digit check.** At p ≈ log n even the leading digit is useless: by Benford it is < p/2 with probability 1 − (log 2 + o(1))/log p.
  The saving in Σ 1/p is then Σ 0.69/(p log p) < ∞.

Heuristically, then, the primes p ≤ (log n)^{1+o(1)}, with total mass log log log n + O(1), are the part of 377 beyond current
techniques. This argument only covers p log p < log n. We have not shown that the range log n < p < (log n)^{1+η} (mass about log(1+η)) is out of reach. For them the question is purely about the middle digits of one integer in many bases.
- The two-base integer analogue of Furstenberg's intersection conjecture is known: Glasscock–Moreira–Richter,
  J. London Math. Soc. 2024, arXiv:2007.05480.
- 377 needs an r-base version with r ≈ log p bases and a power-saving count. That is not known.

## Corollary 3″ and Theorem 4′ (added 2026-12-27)

**Corollary 3″.** f(n) = Σ_{p ≤ log n, p ∤ C(2n,n)} 1/p + O(1).

*Proof.* Apply Theorem 3′ with η = 1. The primes in (log n, (log n)²] have total reciprocal mass log 2 + o(1) by Mertens, so dropping them changes f(n) by at most log 2 + o(1). ∎

So Erdős 377 is exactly the statement that the primes p ≤ log n for which n is free carry O(1) reciprocal mass. That is also the range where, for p log p < log n, no digit of n varies smoothly with p (see the heuristic above).

**Theorem 4′.** For every ε > 0 there is C(ε) such that, for large x,

  #{n ≤ x : f(n) > C(ε)} ≤ x^{1 − (log 2 − ε)/log log x}.

This improves the exponent 0.2 of Theorem 4 to log 2 − ε ≈ 0.693.

*Proof.*
- Fix η > 0 with log 2/(1+η) > log 2 − ε/2, and let C(ε) be the constant C_η of Theorem 3′.
- Let n ∈ (√x, x] be large with f(n) > C(ε). By Theorem 3′, n is free for some odd prime p ≤ (log n)^{1+η} ≤ (log x)^{1+η}. (If n were free for none of them, the sum in Theorem 3′ would be 0.)
- For a fixed odd p, the n ≤ x that are free for p have at most ⌊log x/log p⌋ + 1 base-p digits, each in {0, …, (p−1)/2}. So their number is at most ((p+1)/2)^{log x/log p + 1} = ((p+1)/2) · x^{1−θ_p}, with θ_p = log(2p/(p+1))/log p.
- Since log(1+1/p) ≤ 1/p, we have θ_p ≥ (log 2 − 1/p)/log p.
  - If log log x ≤ p ≤ (log x)^{1+η}, this gives θ_p ≥ (log 2 − 1/log log x)/((1+η) log log x).
  - If p < log log x, then θ_p ≥ log(3/2)/log log log x, which is larger.
- Summing over the ≤ (log x)^{1+η} primes p, each contributing at most (log x)^{1+η} x^{1−θ_p}, gives at most (log x)^{2+2η} · x^{1 − (log 2 − o(1))/((1+η) log log x)}.
- Since (log x)^{2+2η} = x^{o(1/log log x)}, this is at most x^{1 − (log 2 − ε)/log log x} for large x. The n ≤ √x add at most √x, which is smaller. ∎

*Remark.* This is the limit of the single-prime union bound. Being free for one prime adds only 1/p to f(n), so the true exceptional set is presumably much smaller, possibly finite (that is exactly 377). Doing better requires counting n that are free for many primes at once, which is the hypothesis (H) territory of Theorem 5.
