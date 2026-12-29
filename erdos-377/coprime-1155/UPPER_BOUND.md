# Counting n with C(2n,n) coprime to a fixed set of odd primes: an unconditional upper bound

Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). 28 Dec 2026.
Status: **[paper proof, unrefereed]**. The deep input is a theorem of Corso and Shmerkin; our part is the short deduction below.
**Correction (28 Dec 2026): this is not new.** The same bound, with the same proof from Corso–Shmerkin Cor. 1.17, is
Lemma "slice" in J. Lopez, *Exceptional values of a prime sum for central binomial coefficients* (23 Dec 2026,
github.com/Javilop/erdos-377-prime-windows), stated for any interval of length H: the count of n with S ⊆ M(n) is
≪ H^{max(0,1−b(S))+ε}, and 1−b(S) = s−(d−1). We missed it when we checked for prior work. Credit goes to Lopez;
this note is kept only as an independent write-up.

## Statement

For a prime p ≥ 3 let α_p = log((p+1)/2) / log p. For distinct odd primes p_1, …, p_d let s = α_{p_1} + … + α_{p_d}.

**Theorem.** For every ε > 0 there is C = C(ε; p_1,…,p_d) with

  #{ 0 ≤ n < N : gcd(C(2n,n), p_1⋯p_d) = 1 } ≤ C · N^{max(s−(d−1), 0) + ε}  for all N ≥ 1.

This is the upper-bound half of Conjecture 1.4 in H. Yu, *Fractal projections with an application in number theory*
(arXiv:2004.05924). Remark 1.5 there says the bound was known only under Schanuel's conjecture.

| primes | s | exponent max(s−(d−1),0) |
|---|---|---|
| 3, 5 | 1.31354 | 0.31354 (already from Glasscock–Moreira–Richter, JLMS 2024) |
| 3, 5, 7 (Graham's 105, Erdős #376) | 2.02595 | **0.02595**, which is Pomerance's heuristic exponent |
| 3, 5, 11 | 2.06076 | 0.06076 |
| 3, 5, 13 | 2.07219 | 0.07219 |
| 3, 5, 7, 11 | 2.77317 | **0**, so the count is N^{o(1)} |

Yu (arXiv:2004.05924, introduction) showed unconditionally only that *at least one* of the bounds for {3,5,7}, {3,5,11}
and {3,5,13} holds. The theorem gives all three.

**Corollary.** Let g(n) be the least odd prime factor of C(2n,n). Then #{n ≤ N : g(n) > 11} ≤ N^{o(1)}.
More generally, #{n ≤ N : g(n) > K} ≤ N^{o(1)} for every K ≥ 11.
Erdős, Graham, Ruzsa and Straus (1975) asked whether g(n) is bounded. Finiteness of these sets would answer that, and
it is still open. Our computation (`RESULT.md`) finds only n = 3160 up to 10^100000.

## Input: Corso–Shmerkin, Corollary 1.17

E. Corso and P. Shmerkin, *Dynamical self-similarity, L^q-dimensions and Furstenberg slicing in R^d*, arXiv:2409.04608 (2024).
Their Corollary 1.17 has these hypotheses:
- p_1, …, p_d ≥ 2 are pairwise multiplicatively independent integers;
- A_j ⊂ [0,1) is closed and invariant under x ↦ p_j x mod 1;
- s = Σ dim_H A_j;
- for every ε > 0 and K ≥ 1 there is C_{ε,K} such that the following holds for all affine maps g_j whose slopes are bounded above by K:

  |g_1(A_1) ∩ … ∩ g_d(A_d)|_δ ≤ C_{ε,K} δ^{−max(s−(d−1),0)−ε} for 0 < δ ≤ 1.

Here |E|_δ is the δ-covering number. Their proof (§6.2) applies in particular to restricted-digit sets A(p, D).

## Deduction

1. **Digit sets.** Put h_j = (p_j − 1)/2 and A_j = { Σ_{i≥1} a_i p_j^{−i} : a_i ∈ {0,…,h_j} } ⊂ [0, 1/2].
   A_j is closed. It is invariant under x ↦ p_j x mod 1, which shifts the digits.
   It has dim_H A_j = log(h_j+1)/log p_j = α_{p_j}. Distinct primes are pairwise multiplicatively independent.
2. **Kummer.** p ∤ C(2n,n) iff adding n + n in base p has no carry, that is, iff every base-p digit of n is ≤ (p−1)/2.
3. **Embedding.** Fix N and let L_j be least with p_j^{L_j} ≥ N. Take 0 ≤ n < N with p_j ∤ C(2n,n).
   Then n = Σ_{i<L_j} c_i p_j^i with c_i ≤ h_j, so n / p_j^{L_j} ∈ A_j.
   With g_j(y) = (p_j^{L_j}/N)·y we get n/N ∈ g_j(A_j).
   The slope λ_j = p_j^{L_j}/N lies in [1, p_j), so every slope is ≤ K := max p_j, for every N.
4. **Count.** Let S_N be the set of n < N with C(2n,n) coprime to p_1⋯p_d.
   Then {n/N : n ∈ S_N} ⊂ g_1(A_1) ∩ … ∩ g_d(A_d), and these points are 1/N apart.
   An interval of length 2/N contains at most 3 of them, so #S_N ≤ 3·|∩_j g_j(A_j)|_{1/N} ≤ 3 C_{ε,K} N^{max(s−(d−1),0)+ε}. ∎

## Remarks and limits
- The constant comes from ergodic-theoretic and additive-combinatorial arguments and is not effective.
  The bound does not give finiteness, even when the exponent is 0.
- The constant depends on the primes, so it does not give the uniformity over growing primes that Erdős 377 would need.
  For that reduction see `../f_little_o_loglog.md` and the barrier in `RESULT.md`.
- Lower bounds, that is infinitely many n for {3,5,7}, are a different matter: Bloom–Croot (arXiv:2509.02835), Erdős #376.
