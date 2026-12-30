# Erdős 175: a prime power of exponent (log n / log log n)^{1/3} divides C(2n,n)

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 30 Dec 2026.
Status: **[paper proof, unrefereed]**. Corrections welcome.

## Statement

Let F(n) = max_p v_p(C(2n,n)), the largest e such that p^e | C(2n,n) for some prime p. Erdős problem #175
(erdosproblems.com/175) asked to show that C(2n,n) is not squarefree for n ≥ 5. This was proved by Sárközy (large n),
Granville–Ramaré and Velammal. The page also records these follow-up questions:
- Sander: F(n) → ∞ (1992), and F(n) ≫ (log n)^{1/10−o(1)} (1995).
- Erdős–Kolesnik (Discrete Math. 200, 1999): **F(n) ≫ (log n)^{1/4−o(1)} for all n**.
- Still open: whether F(n) ≫ log n for all n. (F(n) ≪ log n is easy.)

**Theorem.** There is an absolute constant c > 0 such that, for all large n,

  F(n) = max_p v_p(C(2n,n)) ≥ c · (log n / log log n)^{1/3}.

More precisely, put log Y = C(log n)^{2/3}(log log n)^{1/3} and L = ⌊log n/log 2Y⌋ ≍ (log n/log log n)^{1/3}.
Then the primes p ∈ (Y, 2Y] have on average at least (1/2 − o(1))L carries when n + n is added in base p.

This improves the exponent 1/4 to 1/3. The main question, whether F(n) ≫ log n, stays open.

## Idea

By Legendre's formula, v_p(C(2n,n)) = Σ_{j≥1} (⌊2n/p^j⌋ − 2⌊n/p^j⌋), and each term is 1 exactly when {n/p^j} ≥ 1/2. So

  v_p(C(2n,n)) = #{ j ≥ 1 : {n/p^j} ≥ 1/2 }.                                (1)

For p ≈ Y, the j-th phase x ↦ n/x^j is a monomial of height T_j = n/Y^j ≤ Y^{L}. Vinogradov's method equidistributes
{n/p^j} over primes p ∈ (Y, 2Y] once Y^{c/L²} beats logarithms. That needs log Y ≫ L² log log Y, which with L = log n/log Y
gives the scale above. Then every digit position j ≤ L − 2 carries for about half of the primes. Averaging over p, some prime
has about L/2 carries. (Erdős–Kolesnik's exponent 1/4 corresponds to a saving of about 1/k³ for such sums over primes.
The Vaughan + Vinogradov route below saves c/k².)

## Proof

Fix j with 1 ≤ j ≤ L − 2. Let ℓ = log Y, H = ℓ, and

  S_j(h) = Σ_{Y<m≤2Y} Λ(m) e(h n m^{−j}),  1 ≤ h ≤ H.

**Claim.** |S_j(h)| ≪ Y ℓ⁴ Y^{−c′/(2L²)}, with c′ > 0 absolute.

Given the Claim, the condition ℓ³ ≥ C(log n)² log ℓ makes the right side o(Y/ℓ²). By the Erdős–Turán inequality (weighted,
H = ℓ), the points {n/m^j}, weighted by Λ(m) on (Y, 2Y], have discrepancy o(1), uniformly in j ≤ L − 2. Prime powers
contribute O(√Y ℓ). So #{p ∈ (Y,2Y] : {n/p^j} ≥ 1/2} ≥ (1/2 − o(1))·Y/ℓ for every such j. Summing over j and using (1),

  Σ_{Y<p≤2Y} v_p(C(2n,n)) ≥ (1/2 − o(1))(L − 2)·Y/ℓ,

while there are only (1 + o(1))Y/ℓ primes in (Y, 2Y]. Hence some prime p has v_p ≥ (1/2 − o(1))L. ∎

**The tool** (as in `erdos-377/small-primes/G_SMALL.md`, Theorem V). T. Tao, *254A Notes 5*, Theorem 2(ii):
if 2 ≤ N ≪ T, I is an interval of length ≤ N, and |φ^{(r)}| = exp(O(r²))·T/N^r on I for all r ≥ 1, then T ≤ N^k implies
Σ_{n∈I} e(φ(n)) ≪ N^{1−c₀/k²}, with c₀ absolute.

**Monomial phases satisfy the hypothesis.** Let φ(c) = B·c^{−j} with B > 0, on c ∈ [X′, X′(1 + 1/j)]. Then
|φ^{(r)}(c)| = j(j+1)⋯(j+r−1)·B c^{−j−r} = [Π_{i<r}(1 + i/j)]·(B c^{−j})·(j/c)^r. The bracket lies in [1, e^{r²}].
Also B c^{−j} ∈ [T/e, T] with T := B X′^{−j}, and (j/c)^r ∈ [e^{−r}N^{−r}, N^{−r}] with N := X′/j.
So the hypothesis holds with these T and N. An interval [X, 2X] splits into O(j) such pieces, of total length X.

**Proof of the Claim.** Apply Vaughan's identity with U = V = Y^{1/3}. Note that j ≤ L − 2 and (2Y)^{L} ≤ n give
T ≥ Y²·2^{−L} ≥ Y on every piece.

*Type I.* The inner sums are Σ_{c∈(Y/b,2Y/b]} (log c) e(hn b^{−j} c^{−j}) with b ≤ Y^{2/3}. The phase is a monomial with
B = hn b^{−j}. Each piece has N = X′/j ≥ Y^{1/3}/(2L) ≥ Y^{1/4}, and T ≤ hn ≤ N^{k} with k := ⌈4 log(ℓn)/ℓ⌉ ≤ 4L + 5.
The tool gives N^{1−c₀/k²} per piece, so ≪ X·Y^{−c′/L²} for the c-sum. Here N ≥ Y^{1/4} and k ≤ 5L, so N^{−c₀/k²} ≤ Y^{−c₀/(100L²)}, and c′ := c₀/100.
Partial summation handles log c. Summing over b gives ≪ Yℓ²Y^{−c′/L²}.

*Type II.* Take b ∈ (M, 2M] with Y^{1/3}/2 ≤ M ≤ 2Y^{2/3}. Apply Cauchy–Schwarz in c, then the Weyl–van der Corput
inequality in b with Q = Y^{1/6}. The differenced phase is **exactly a monomial**:

  hn((b+q)^{−j} − b^{−j}) c^{−j} = −hn·β·c^{−j},  where β = b^{−j}(1 − (1 + q/b)^{−j}) ≍ (jq/b)·b^{−j}.

Here jq/b ≤ 2L·Y^{−1/6} ≤ 1. So the tool applies with T₂ ≍ T·jq/M ≥ T/M ≥ Y^{4/3}/2 ≫ N, and T₂ ≤ N^{5L} for large n.
Each inner sum over I(b,q) is ≪ X·Y^{−c′/L²}, where X ≍ Y/M. The diagonal q = 0 contributes ≪ Y²ℓ⁴/Q, and
Σ_b τ(b)τ(b+q) ≪ Mℓ³. So |S_M|² ≪ Y²ℓ⁶(Q^{−1} + Y^{−c′/L²}), hence |S_M| ≪ Yℓ³Y^{−c′/(2L²)}.
The O(ℓ) dyadic ranges give the Claim. ∎

**Parameters.** We need Y^{c′/(2L²)} ≥ ℓ⁶, that is, c′ℓ/(2L²) ≥ 6 log ℓ. With L = log n/ℓ this reads ℓ³ ≥ (12/c′)(log n)²·log ℓ,
which holds for ℓ = C(log n)^{2/3}(log log n)^{1/3} with C large. Then L ≍ (log n)^{1/3}(log log n)^{−1/3}.

## Corollary: every prime signature occurs (answers a forum question)

On the #175 forum (22 Aug 2025), DesmondWeisenberg asked: if S is a multiset of positive integers and n is large in terms of S,
does C(2n,n) have a divisor whose prime signature is S? If so, how large must n be? (A divisor d = ∏ p_i^{e_i} with distinct
p_i has signature S = {e_i}, and it divides C(2n,n) iff v_{p_i}(C(2n,n)) ≥ e_i for every i.)

**Corollary.** There is an absolute constant C such that, if S = {e₁, …, e_r} with e = max e_i and

  log n ≥ C·e³·log(e + 2)  and  r ≤ exp((log n)^{2/3}),

then C(2n,n) has a divisor with prime signature S. In fact, a proportion ≥ 1/9 of the primes in (Y, 2Y] satisfy
v_p(C(2n,n)) ≥ L/4, with Y and L as above.

*Proof.* For p ∈ (Y, 2Y], v_p ≤ log 2n/log p ≤ L + 2. Let m be the number of primes with v_p ≥ L/4. Then
Σ_p v_p ≤ (L/4)·π + (L+2)·m, where π = #primes in (Y, 2Y]. The Theorem's proof gives Σ_p v_p ≥ (1/2 − o(1))(L−2)π.
So m ≥ (1/4 − o(1))·π·L/(L+2) ≥ π/9. Choose r of these primes. This needs L/4 ≥ e, which holds once
(log n/log log n)^{1/3} ≥ Ce, and r ≤ π/9. ∎

The necessary condition is only 2^{e} ≤ p^{e} ≤ 2n, i.e. log n ≳ e. So the true threshold lies between e and e³ log e,
on the log n scale.

## Check (`check_valuation.py`)
For a random n ≈ 10^5000 and the 353 primes in (3000, 6000], each with about 1323 base-p digits:
- the identity (1) was confirmed against the carries of n + n;
- at each digit position j, the share of primes with {n/p^j} ≥ 1/2 lay in [0.414, 0.584], with mean 0.5000.
  That is the spread expected from 353 independent fair coins (±3σ ≈ ±0.08).
- The mean of v_p was 686, against 661 for half the digit count. (Smaller primes have more digits.)
This illustrates the equidistribution. It is not evidence about the asymptotic exponent.

## Prior work and credits
- Erdős problem #175 page and forum (read 30 Dec 2026). Sander (1992, 1995); Erdős–Kolesnik, *Prime power divisors of binomial
  coefficients*, Discrete Math. 200 (1999), 101–117: F(n) ≫ (log n)^{1/4−o(1)}. Granville–Ramaré (1996); Velammal (1995).
- Vinogradov-type sums over primes with phases N/p, valid for log N up to (log P)^{3/2−ε}, are used in Bui–Naprienko–Pratt–Zaharescu,
  arXiv:2605.21221, Prop. 4.3. They cite Matomäki–Radziwiłł–Shao–Tao–Teräväinen (Singmaster), Prop. 1.13. Our Claim is the
  monomial analogue n/p^j, proved directly by Vaughan's identity and Tao's Theorem 2(ii).
- A literature search (the #175 page and forum, census repositories by davidbp87-droid that cite Erdős–Kolesnik as the current bound,
  arXiv, web) found no improvement of the exponent 1/4. If you know one, please open an issue.
