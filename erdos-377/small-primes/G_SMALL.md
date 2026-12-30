# Every C(2n,n) has an odd prime factor at most (log n)^ε

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 28 Dec 2026.
Status: **[paper proof, unrefereed]**. Corrections welcome.

## Statement

Let g(n) be the least odd prime factor of C(2n,n). Whether g(n) is bounded has been open since
Erdős, Graham, Ruzsa and Straus (Math. Comp. 29, 1975). A positive answer to Erdős problem 377 would imply it.

**Theorem.** Fix θ ∈ (0,1) and put P = (log n)^θ. There is η = η(θ) > 0 such that, for n ≥ n₀(θ),

  #{ p prime, P < p ≤ 2P : p | C(2n,n) } ≥ Σ_{P<p≤2P} (1 − α_p) − O_θ(P^{1−η}),  where α_p = log((p+1)/2)/log p.

The right side is at least (0.63 + o(1))·π(P)/log P. In particular, g(n) ≤ 2(log n)^θ for every fixed θ > 0
and all large n, that is, **g(n) = (log n)^{o(1)}**.

**Before this.**
- Lopez's pointwise theorem for primes above log n (see Prior work) gives g(n) ≤ (log n)^{1+o(1)}.
- Every published pointwise method stops near p ≈ log n.
  - Mori (Remark 8) says his argument "relies on n/p^j varying slowly with p, which fails … for p up to about log n/log log n".
  - Lopez's short-interval lemma has the same restriction.
  - Lopez's results for p ≤ log n hold for almost all n, not for every n.
- Tao (377 forum, 29 Aug 2025) calls the very small primes the hard part of the problem.

The theorem is the first pointwise result in the range p ≤ (log n)^{1−δ} that we know of.
It does not bound g(n), so Erdős 377 stays open.

## The idea

For fixed L the phases n/p^j vary too fast with p. But the **top** base-p digit of n depends only on
the fractional part of u/log p, where u = log n. Write u/log p = L + φ with L = ⌊u/log p⌋ and φ ∈ [0,1).
Then p^L ≤ n < p^{L+1}, and the top digit of n is

  d = ⌊n/p^L⌋ = ⌊p^φ⌋.

The phase u/log x is smooth on [P,2P]. Its derivatives *decrease* with the order, so van der Corput applies.
Its curvature in log x (the function 1/y is not linear) also makes the bilinear (Type II) sums work.
For the purely multiplicative phase t·log p, Type II sums factor and the method fails.

## Proof

**Step 1 (Kummer).** If φ = {u/log p} ≥ α_p, then n/p^L = p^φ ≥ (p+1)/2. So the top digit d is at least
(p+1)/2, since (p+1)/2 is an integer. Then 2d ≥ p+1, so adding n+n in base p carries at the top digit,
and p | C(2n,n). The function α_t = log((t+1)/2)/log t is increasing. So for P < p ≤ 2P the interval
B = [α_{2P}, 1) lies inside [α_p, 1), and

  |B| = log(4P/(2P+1))/log(2P) ≥ 0.64/log(2P)  (P ≥ 10).

It therefore suffices to show that {u/log p} is equidistributed for primes p ∈ (P,2P], with discrepancy at most P^{−η}.

**Step 2 (Erdős–Turán).** Let w = Λ restricted to (P,2P], and let W = Σ w(m) ~ P. For every H ≥ 1, the
w-weighted discrepancy D of the points {u/log m} satisfies

  D ≤ 1/(H+1) + 3 Σ_{h=1}^{H} (1/h)·|S(h)|/W,  where S(h) = Σ_{P<m≤2P} Λ(m) e(h u/log m)

(Montgomery, *Ten Lectures*, Ch. 1, Cor. 1.1, for any finite measure). Prime powers p^k with k ≥ 2 carry
total weight O(√P log P). So the Theorem follows from the next lemma, taking H = P^{η₀/2} with η = η₀/3.

**Lemma E.** Let A > 2/3 be fixed. There are η₀ = η₀(A) > 0 and P₀ such that

  |S(h)| ≤ P^{1−η₀}

for P ≥ P₀, u = P^A and 1 ≤ h ≤ P^{η₀}.

(Here u = log n = P^{1/θ}, so A = 1/θ > 1.)

### Proof of Lemma E

Put F(y) = hu/y and f(x) = F(log x) = hu/log x.

*Derivatives.* With signed Stirling numbers s(r,i), we have (d/dx)^r G(log x) = x^{−r} Σ_{i=1}^{r} s(r,i) G^{(i)}(log x).
The term i = 1 dominates, because each further y-derivative of y^{−k} gains a factor O_r(1/log x).
This gives, uniformly for x ∈ [P, 2P] and P ≥ P₀(r):

  f^{(r)}(x) = (−1)^r (r−1)! · hu · x^{−r} (log x)^{−2} · (1 + O_r(1/log P)).                (D1)

So f^{(r)} has constant sign, and its modulus lies between λ and 2^{r+3}λ on any subinterval of [P/2, 4P].

*Van der Corput.* We use the r-th derivative test with an absolute constant (Titchmarsh 5.11, 5.13;
Heath-Brown, arXiv:1601.04493, §1). Let r ≥ 3 and R = 2^{r−1}, and suppose λ ≤ |F^{(r)}| ≤ αλ on (a, b], with b − a ≥ 1. Then

  |Σ_{a<l≤b} e(F(l))| ≪ α^{2/R}(b−a)λ^{1/(2R−2)} + (b−a)^{1−2/R} λ^{−1/(2R−2)}.

Call a smooth phase on an interval of length N, with |F^{(r)}| ≍_r T·N^{−r} for every fixed r, "of size T".
If T ≥ N^{β} for some fixed β > 0, the test gives

  Σ e(F) ≪ N^{1−κ},  κ = κ(β, log T/log N) > 0.                (VdC)

Proof of (VdC): if log T/log N =: B ≥ 1, take r = ⌊B⌋+2, so that λ ∈ [N^{−2}, N^{−1}] up to constants.
Then both terms are ≪ N^{1−1/(2R)}, because 2/R − 1/(R−1) ≥ 1/(2R) for R ≥ 4. If β ≤ B < 1, take r = 3, so λ ≍ N^{B−3}.
Then the terms are ≪ N^{2/3} and N^{1−B/6}.

*Vaughan's identity* (Iwaniec–Kowalski, Prop. 13.4) with U = V = P^{1/3}. For m > U, Λ(m) is a combination of:
- (I₁) Σ_{bc=m, b≤U} μ(b) log c;
- (I₂) Σ_{bc=m, b≤UV} a_b, with |a_b| ≤ log b;
- (II) Σ_{bc=m, b>U, c>V} a_b Λ(c), with |a_b| ≤ τ(b).

*Type I.* For b ≤ P^{2/3}, the inner sum runs over c ∈ (P/b, 2P/b], an interval of length N₁ = P/b ≥ P^{1/3}.
Its phase is c ↦ f(bc). By (D1), b^r f^{(r)}(bc) ≍ hu·c^{−r}/log²P, so the phase has size T = hu/log²P ≥ N₁^{A/2}.
By (VdC) and partial summation (for the weight log c), the inner sum is ≪ (P/b)^{1−κ₁} log P. Summing over b gives ≪ P^{1−κ₁/3} log²P.

*Type II.* Split b dyadically into (M, 2M] with P^{1/3}/2 ≤ M ≤ 2P^{2/3}; there are O(log P) pieces.
By Cauchy–Schwarz in c (Σ Λ(c)² ≪ (P/M) log P),

  |S_M|² ≪ (P/M) log P · Σ_{c≍P/M} |Σ_b a_b 1_{P<bc≤2P} e(f(bc))|².

Apply the Weyl–van der Corput inequality in b with 1 ≤ Q ≤ M (Iwaniec–Kowalski Lemma 8.17, or Graham–Kolesnik Lemma 2.5),
then swap the sums. The c-sum for given b, q runs over an interval I(b,q) of length ≍ P/M =: N₂. This gives

  Σ_c |…|² ≪ (M/Q) Σ_{|q|<Q} Σ_b |a_{b+q} a_b| · |Σ_{c∈I(b,q)} e(Δ_{b,q}(c))|,  where Δ_{b,q}(c) = f((b+q)c) − f(bc).

The diagonal q = 0 contributes ≪ (M/Q)·P log³P.

For q ≠ 0 we use the exact formula

  Δ_{b,q}(c) = ∫_{log b}^{log(b+q)} F′(log c + s) ds,

so Δ^{(r)}(c) = ∫ (d/dc)^r [F′(log c + s)] ds. Apply the Stirling expansion to G(y) = F′(y+s) = −hu (y+s)^{−2}.
The leading term is s(r,1)·G′ = (−1)^{r−1}(r−1)!·2hu (log c + s)^{−3}, and the other terms are smaller by O_r(1/log P).
For s in the range of integration, c·e^s ∈ (P, 2P]. Hence, with δ = log(1+q/b) ≍ q/M,

  Δ^{(r)}(c) = (−1)^{r−1} 2(r−1)! · hu·δ · c^{−r} (log P)^{−3} · (1 + O_r(1/log P)).

This has constant sign, so Δ is a phase of size T₂ ≍ hu·q/(M log³P) on an interval of length N₂ ≥ P^{1/3}/2.
Since q ≥ 1, M ≤ 2P^{2/3} and A > 2/3, we have T₂ ≥ P^{(A−2/3)/2} ≥ N₂^{β} with β = (3A−2)/4 > 0.

The curvature of F(y) = hu/y is what makes T₂ large. For F(y) = t·y the phase Δ would not depend on c.

So (VdC) gives Σ_{c∈I(b,q)} e(Δ) ≪ N₂^{1−κ₂}. Using Σ_b τ(b)τ(b+q) ≪ M log³M, the off-diagonal terms contribute
≪ (M/Q)·Q·M log³P·(P/M)^{1−κ₂}. Altogether

  |S_M|² ≪ (P/M) log⁴P · ( PM/Q + PM·(P/M)^{−κ₂} ) ≪ P² log⁴P · ( Q^{−1} + P^{−κ₂/3} ).

With Q = P^{1/6} ≤ M we get |S_M| ≪ P^{1−min(1/12, κ₂/6)} log²P.

The exponents κ₁, κ₂ depend only on A and on an upper bound for log(hu)/log P, which is at most A+1.
This proves Lemma E. ∎

**End of proof.** Take H = P^{η₀/2}. Step 2 gives D ≪ P^{−η₀/2} + P^{−η₀} log P. The weighted number of
m ∈ (P,2P] with {u/log m} ∈ [α_m, 1) is therefore W·(mean of (1 − α_m)) + O(P^{1−η₀/3}). The prime powers are
negligible, and Step 1 converts each such prime into a prime factor of C(2n,n). ∎

## Quantitative version (added 29 Dec 2026)

**Theorem Q.** For every c > 3 log 2 (≈ 2.079) and all large n, C(2n,n) has a prime factor

  p ≤ exp( c · log log n / log log log n ),

so g(n) ≤ (log n)^{(3 log 2 + o(1))/log log log n}. In fact a proportion ≥ (0.64 − o(1))/log P of the primes in
(P, 2P] divide C(2n,n), with log P = c · log log n / log log log n.

**Proof.** Same as above, with every constant tracked. Write ℓ = log P, u = log n and A = log u/ℓ, so that
A → ∞ slowly. We need four facts.

*(i) Derivatives, uniformly in r.* Unsigned Stirling numbers satisfy |s(r,i)| = (r−1)!·e_{i−1}(1, 1/2, …, 1/(r−1))
≤ (r−1)!·H_r^{i−1}/(i−1)!. So in (D1) the terms with i ≥ 2 are at most Σ_{i≥2} i·(H_r/ℓ)^{i−1} = O(log r/ℓ)
times the main term, uniformly in r ≤ ℓ^{1/2}. The same holds for Δ^{(r)}. Below we only use r ≤ 3A + O(1) = O(log ℓ).

*(ii) The derivative test with uniform constants.* Titchmarsh, Theorem 5.13, states the r-th derivative test with
implied constants independent of r. (Even constants as large as r^{O(r)} = exp(O(log ℓ·log log ℓ)) would be harmless below.)
Given a phase on an interval of length N inside [X, 2X] with N ≍ X, whose derivatives satisfy
|φ^{(r)}| ≍ (r−1)!·T·X^{−r}·(1+o(1)) (ratio between max and min at most 2^{r+3}), choose the **least** r ≥ 3 with
λ_r ≤ N^{−1}. Since λ_r/λ_{r−1} ≥ (r−1)/(4X), minimality gives λ_r ≥ N^{−2}/C. Both terms of the test are then
≪ N^{1−1/(2R)} = N^{1−2^{−r}}, using 2/R − 1/(R−1) ≥ 1/(2R) for R = 2^{r−1} ≥ 4. Taking logarithms in λ_r ≤ N^{−1}
gives r ≤ log T/log X + O(1 + r log r/log X).

*(iii) The worst case.* In Type I (c ≥ P^{1/3}) and Type II (N₂ ≥ P^{1/3}/2) every interval has X ≥ P^{1/3}/2. Every
phase size is T ≤ h·u ≤ P^{A+o(1)} (we take h ≤ H = 10ℓ). So r ≤ 3A + O(1) =: r*, and every inner sum saves at least
N^{2^{−r*}} ≥ P^{κ/3} with κ := 2^{−r*} ≫ 8^{−A}. The Type I and Type II bounds above then give, with absolute constants,

  |S(h)| ≪ P·ℓ³·P^{−κ/6}  for 1 ≤ h ≤ 10ℓ.

Here Type I gives Σ_b (P/b)^{1−κ}·ℓ ≪ P·ℓ²·P^{−κ/3}. Type II gives |S_M|² ≪ P²ℓ⁴(Q^{−1} + P^{−κ/3}) with Q = P^{1/6} ≥ P^{κ/3},
so |S_M| ≪ Pℓ²·P^{−κ/6}. The O(ℓ) dyadic pieces cost one more factor of ℓ.

*(iv) Erdős–Turán with H = 10ℓ.* D ≤ 0.1/ℓ + O(ℓ³ log ℓ · P^{−κ/6}). The target interval has |B| ≥ 0.64/ℓ.
So the number of primes found is ≥ (|B| − D)·W/log(2P) − O(√P) > 0 as soon as P^{κ/6} ≥ C ℓ⁵, that is, as soon as

  ℓ · 8^{−A} ≥ C′ log ℓ,  where A = log u/ℓ.

Put ℓ = c·log u/log log u. Then 8^{A} = (log u)^{3 log 2/c}. The left side is ≍ (log u)^{1 − 3 log 2/c − o(1)}, which tends
to infinity when c > 3 log 2, while the right side is O(log log u). The prime powers cost O(√P·ℓ), which is negligible. ∎

**Where the constant 3 log 2 comes from.** The 3 is the factor 1/3 in the shortest interval length P^{1/3} (from U = V = P^{1/3}),
and log 2 comes from van der Corput's saving 2^{−r}. Replacing van der Corput with Vinogradov gives a much better rate (Theorem V).

## Vinogradov version (added 29 Dec 2026)

**Theorem V.** There is an absolute constant C such that, for all large n, C(2n,n) has a prime factor

  p ≤ exp( C · (log log n)^{2/3} · (log log log n)^{1/3} ).

So log g(n) ≪ (log log n)^{2/3}(log log log n)^{1/3}. This is the same shape as the Vinogradov–Korobov zero-free region,
with log t replaced by log log n.

**The tool.** T. Tao, *254A Notes 5: Bounding exponential sums and the zeta function* (2015), Theorem 2(ii).
Let 2 ≤ N ≪ T, let I be an interval of length at most N, and let f: I → ℝ be smooth with

  |f^{(j)}(x)| = exp(O(j²)) · T/N^j  for all j ≥ 1 and x ∈ I                (3)

(an upper and a lower bound, with an absolute O-constant). If k is a natural number and T ≤ N^k, then
(1/N) Σ_{n∈I} e(f(n)) ≪ N^{−c/k²} with c > 0 absolute. The phase is a general smooth function; it need not be T log n.

**Our phases satisfy (3) for every j.**
- *Same-sign lemma.* For G(y) = y^{−1} or G(y) = (y+s)^{−2}, the Stirling expansion (d/dx)^j G(log x) = x^{−j} Σ_i s(j,i) G^{(i)}(log x)
  has all its terms of one sign. Indeed sgn s(j,i) = (−1)^{j−i} and sgn G^{(i)} = (−1)^i (resp. (−1)^{i+1}).
  So |f^{(j)}(x)| is at least the i = 1 term, (j−1)!·hu·x^{−j}·(log x)^{−2}. This holds for every j, with no restriction on j relative to ℓ.
  (Checked symbolically for j ≤ 14 in `vinogradov_signs.py`.)
- *Upper bound.* f(z) = hu/log z is analytic on |z − x| ≤ x/2, where |log z| ≥ ℓ/2. Cauchy's estimate gives
  |f^{(j)}(x)| ≤ j!·(2/x)^j·2hu/ℓ = exp(O(j²))·(hu/ℓ²)·x^{−j}·ℓ. For j ≥ √ℓ the extra factor ℓ ≤ e^{j²} is absorbed.
  For j < √ℓ, use (D1) instead, whose error term is O(log j/ℓ) by (i) of the previous section.
- So the Type I phase c ↦ f(bc) on (P/b, 2P/b] satisfies (3) with N = X = P/b and T₁ = hu/ℓ².
- The Type II phase Δ_{b,q}(c) = ∫ F′(log c + s) ds has an integrand of one sign in s.
  The same two bounds, integrated over s, give (3) with N ≍ P/M and T₂ = δ·hu/ℓ³, where δ = log(1 + q/b).
- In both cases T ≫ N, since T/N ≥ u/(Pℓ³) = P^{A−1}/ℓ³. And T ≤ P^{A} ≤ N^{k} for the integer k := ⌈3A⌉ + 3,
  since N ≥ P^{1/3}/2 and 2^{k} ≤ P (as A = o(ℓ)).

**Rate.** Every inner sum (Type I, and Type II for every q ≠ 0) is ≪ N·N^{−c/k²} ≤ N·P^{−κ/3}, now with κ := c/k² ≍ 1/A².
The rest of the proof of Theorem Q goes through word for word (Q = P^{1/6} ≥ P^{κ/3}), giving

  |S(h)| ≪ P·ℓ³·P^{−κ/6}  for 1 ≤ h ≤ 10ℓ,

so the count of prime factors in (P, 2P] is positive as soon as P^{κ/6} ≥ C ℓ⁵, that is, as soon as

  c·ℓ/(6(3A+3)²) ≥ 5 log ℓ + C,  where A = log u/ℓ.

This holds when ℓ³ ≥ C′(log u)² log ℓ, i.e. for ℓ = C″(log u)^{2/3}(log log u)^{1/3}, where u = log n, log u = log log n. ∎

**Corollary C (counting, uniform in P).** Let 𝒫(n,P) be the set of primes p ∈ (P, 2P] whose top base-p digit of n
is at least (p+1)/2. Every such p divides C(2n,n). Uniformly for

  exp(C(log log n)^{2/3}(log log log n)^{1/3}) ≤ P ≤ log n,

  #𝒫(n,P) = (log 2 + o(1)) · P/log²P.

*Proof.* Run the argument with general ℓ, so A = log u/ℓ ≥ 1. Every inner phase (Type I, and Type II with q ≠ 0)
has T ≥ u/(Pℓ³)·N ≥ N/ℓ³. If T ≥ N^{3/2}, Tao's theorem applies (here k ≤ 3A + 4 is bounded once A is bounded).
If N/ℓ³ ≤ T ≤ N^{3/2}, the phase has |φ″| ≍ T/N² and van der Corput's second-derivative test gives
Σ ≪ N(T/N²)^{1/2} + (N²/T)^{1/2} ≪ N^{3/4} + N^{1/2}ℓ^{3/2}. Since N ≥ P^{1/3}/2, either way every inner sum saves a power of P.
As ℓ increases, A decreases, so the condition ℓ ≥ C(A+2)² log ℓ only gets easier. Take H = ℓ·ω with ω → ∞ slowly.
Then D = o(1/ℓ), at the cost of a slightly larger C. The targets [α_p, 1) differ from B by O(1/ℓ²) = o(|B|), and
|B| = (log 2 + o(1))/ℓ, because 1 − α_p = (log 2 − log(1+1/p))/log p. ∎

For comparison, the heuristic density of prime factors of C(2n,n) in (P, 2P] is 1 − ((p+1)/(2p))^{L+1} ≈ 1. Corollary C
proves pointwise only the top-digit part, a log 2/log P share of it. It is the first pointwise statement of this kind
for primes below log n that we know of.

**Status of the cited tool.** We use Tao's Theorem 2(ii) exactly as stated in the notes (general smooth phase, absolute c).
We read the statement but did not re-derive its proof. Ford (Proc. LMS 85 (2002), Thm. 2) proves the explicit case
f = t log n, ≪ N^{1−1/(133.66 λ²)} with λ = log t/log N, which is not our phase. Heath-Brown (arXiv:1601.04493,
Thm. 1) has constants depending on k, so it cannot be used here with k growing.

## Positive proportion via the second digit (added 30 Dec 2026)

**Theorem P.** There are absolute constants c₁ > 0 and C such that, for all large n and all P with

  exp(C(log log n)^{2/3}(log log log n)^{1/3}) ≤ P ≤ log n,

  #{p ∈ (P, 2P] : p | C(2n,n)} ≥ c₁ · (log P / log log n)² · P/log P.

So for every fixed θ ∈ (0, 1], a proportion ≥ c₁θ² of the primes in ((log n)^θ, 2(log n)^θ] divide C(2n,n). The top digit
alone gives only a proportion ≈ log 2/log P, which tends to 0.

**The key observation.** The second digit is out of reach in general (see Remarks), but not when the top digit is small.
Let 1 ≤ j ≤ (p−1)/2 and

  I_j(p) = [ log(j + ½ + 1/(2p))/log p, log(j+1)/log p ).

If φ = {u/log p} ∈ I_j(p), then p^φ = n/p^L ∈ [j + (p+1)/(2p), j+1). So the top digit is j, and the second digit is
d₂ = ⌊p(p^φ − j)⌋ ≥ (p+1)/2. Adding n + n therefore carries out of position L−1, and p | C(2n,n).
The interval I_j(p) has length ≥ 0.4/((j+1) log p) for p ≥ 11. That is coarse when j is small: resolving all j ≤ J needs
only frequencies h ≈ J, not h ≈ p. The intervals are disjoint from each other and from [α_p, 1).
Their total length over j ≤ J is (log J + O(1))/(2 log p), a positive constant once J = P^{c}.

**Proof.**
1. *Short ranges.* Cut (P, 2P] into ranges R = (Y, Y+Z] with Z = P^{1−η} and η = κ/4. Here κ = min(c₀/(3k²), 1/12) and
   k = ⌈3A⌉ + 5, as in Theorem V. On R we have log p ∈ [log Y, log Y + P^{−η}]. So the endpoints of I_j(p) move by at most
   log(j+1)·P^{−η}/ℓ². For j ≤ J := P^{η/2}, every I_j(p) with p ∈ R contains a common interval I_j^R of length
   |I_j(Y)|·(1 − O(ℓP^{−η/2})).
2. *Exponential sums on R, for 1 ≤ h ≤ P^{1/2}.* Run Vaughan's identity on m ∈ R. In Type I, the inner c-intervals have
   length ≥ P^{1/3−η}, and Lemma-tools gives ≪ ℓ²·X·P^{−κ} = ℓ²·(length)·P^{η−κ}. In Type II, Cauchy–Schwarz and
   Weyl–van der Corput with Q = P^{1/6} give |S_M|² ≪ Z²ℓ⁶(Q^{−1} + P^{η−κ}). The phase sizes satisfy T ≤ hu ≤ P^{A+1/2} ≤ X^{k}.
   Hence S_R(h) := Σ_{m∈R} Λ(m) e(hu/log m) ≪ Z·ℓ⁴·P^{−κ/4}.
3. *Erdős–Turán for the union of J intervals, with H = P^{η}.* The error is ≤ J·D, where
   D ≪ 1/H + ℓ⁵P^{−κ/4}. So J·D ≪ P^{−κ/8}(1 + ℓ⁵), which is o(1) once P^{κ/8} ≥ ℓ⁶. This is the same kind of
   threshold as in Theorem V, met for log P ≥ C(log log n)^{2/3}(log log log n)^{1/3}.
4. *Main term.* Σ_{j≤J} |I_j^R| ≥ (log J − O(1))/(2(ℓ+1)) = η/4 − o(1) = κ/16 − o(1). By Huxley's theorem, primes in R
   carry weight W_R = (1+o(1))Z. Prime powers are negligible. So R contains ≥ (κ/16 − o(1))·Z/log P primes p with
   φ(p) ∈ ∪_j I_j(p). Summing over the ranges R, and using κ ≍ 1/A² = (log P/log log n)² (A ≥ 1), proves the theorem. ∎

**Check.** For n ≈ 10^20000, the event "top digit j ≤ J and second digit ≥ (p+1)/2" matched φ ∈ I_j(p) for every prime
(0 mismatches), and the counts matched Σ_{j≤J} |I_j(p)|:

| P | J | observed | predicted | fraction of primes |
|---|---|---|---|---|
| 1000 | 100 | 40 | 40.5 | 0.30 |
| 5000 | 300 | 176 | 172.0 | 0.31 |
| 20000 | 1000 | 611 | 629.3 | 0.32 |

Script: `check_second.py`.

**Limits.** Third and later digits need resolution ≈ 1/(p·j·log p) in φ, which brings back the square-root barrier.
The proportion c₁θ² decays at small scales. Summed against 1/p, this lowers f(n) by only O(1), so
f(n) ≤ log log log n + O(1) keeps its constant 1.

## Checks
- **Top-digit formula.** For random n ~ 10^2000 and 10^20000 and θ ∈ {0.3, 0.5, 0.7, 0.9}, {log n/log p} ≥ α_p agreed with
  the directly computed top digit being ≥ (p+1)/2 for every prime tested: 0 mismatches.
- **Counts.** The number of bad-top-digit primes tracked Σ(1−α_p). For n ~ 10^20000 and θ = 0.9 it was 110 against 107.1
  predicted; for θ = 0.7 it was 21 against 20.3.
- **Exponential sums.** For P = 10^5 and 10^6, with u = P^{1.5}, P^2 and P^3, |S(h)|/W is about 1/√π(P),
  i.e. square-root cancellation. A run at u = P^4 was invalid because double precision has no fractional bits at that size.
- **Up to P = log n.** For n ≈ 10^20000 (log n ≈ 46052), the counts in (P, 2P] against Σ(1−α_p) were:
  P = 1000: 16 vs 12.8; P = 4000: 40 vs 36.5; P = log n/4: 98 vs 84.1; P = log n/2: 166 vs 146.0; P = log n: 257 vs 257.5.
  The digit criterion had 0 mismatches. Script: `check_nearlog.py`.
- Script: `check_topdigit.py`.

## Remarks
- **Rate of decay.** Theorem Q (van der Corput): log g(n) ≤ (3 log 2 + o(1))·log log n/log log log n.
  Theorem V (Vinogradov, via Tao's smooth-phase estimate): log g(n) ≪ (log log n)^{2/3}(log log log n)^{1/3}.
- **What this does not do.** Only the top digit is used, and it excludes only a fraction ≈ log 2/log p of the primes.
  So the reciprocal mass of the free primes drops by only O(1), and f(n) ≤ log log log n + O(1) is not improved.
- **Why deeper digits are out of reach in general (barrier, 30 Dec 2026; Theorem P handles the case of a small top digit).** The second digit is ≥ (p+1)/2 iff
  {p^{φ}} ≥ 1/2 + 1/(2p), with φ = {u/log p}. Locally n/p^{L} = p^{φ}, but L = ⌊u/log p⌋ changes by about u/(Pℓ²) ≫ 1 between
  consecutive integers when P ≤ (log n)^{1−δ}. So no short stretch of primes shares one L, and the only handle is φ itself.
  Expanding e(t·m^{φ}) in e(hφ), stationary phase gives coefficients of size ≈ (hℓ)^{−1/2} for h up to ≈ tPℓ. That is a
  total coefficient mass of about √(tP). Beating it would need |S(h)| ≤ P^{1/2−δ}, better than square-root cancellation,
  which no exponential-sum method gives. Above log n, L is locally constant and the second digit has the smooth phase n·x^{−L}.
  That is where Mori and Lopez work. A different idea is needed for the second digit below log n.
- **Related open question.** The theorem says nothing about fixed sets of primes such as {3,5,7,11}, so it does not
  show that g(n) is bounded.

## Prior work and credits
- P. Erdős, R. L. Graham, I. Z. Ruzsa, E. G. Straus, *On the prime factors of C(2n,n)*, Math. Comp. 29 (1975).
- R. Mori, Zenodo doi:10.5281/zenodo.24242760 (v2, 15 Nov 2026), Remark 8: his method works only for p ≳ log n/log log n.
- J. Lopez, github.com/Javilop/erdos-377-prime-windows (23 Dec 2026):
  - pointwise asymptotics for primes above log n, which give g(n) ≤ (log n)^{1+o(1)};
  - results for p ≤ log n that hold for almost all n.
- T. Tao, comment on erdosproblems.com/forum/thread/377 (29 Aug 2025).
- T. Tao, 254A Notes 5 (2015), Theorem 2(ii): Vinogradov's estimate for general smooth phases.
- K. Ford, Proc. London Math. Soc. 85 (2002); D. R. Heath-Brown, arXiv:1601.04493 (compared, not used).
- Tools: Vaughan's identity; van der Corput's r-th derivative test; the Weyl–van der Corput inequality; Erdős–Turán.
- Our literature check covered the papers above, the 377 page, its forum thread and a web search. We found no
  pointwise result for p ≤ (log n)^{1−δ}. If you know one, please open an issue.
