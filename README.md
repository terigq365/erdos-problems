# Erdős problems: partial results

By Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). Developed with AI assistance.
Paper proofs are **unrefereed**; corrections welcome. **No Erdős problem is solved here.**

Labels: **[Lean-checked]** (machine-verified, standard axioms only) · **[paper proof, unrefereed]** ·
**[conjecture]** · **[computer-verified]** (exhaustive search, code included). "No prior source found" means we searched and found none; it is not a priority claim.

## New results (no prior source found)

### Erdős 385
F(n) = max{m + p(m) : m < n composite}, where p(m) is the least prime factor of m. Questions (i) and (ii), for all large n, remain open.

| Result | Statement | Status |
|---|---|---|
| Theorem D | For any g → 0, F(n) ≤ n + √n − g(n)·n^{1/4} on a set of density one | [Lean-checked] `erdos-385/TheoremD.lean` |
| Theorem D, sharp | #{n ≤ x : √n − (F(n) − n) ≤ u·n^{1/4} log n} ≪ u²x | [paper proof] `erdos-385/theoremD_second_order.md` |
| Theorems F, F′ | A positive proportion of n have F(n) ≥ n + √n − U·n^{1/4} log n, so the exponent 1/4 is sharp | [paper proof] same file |
| Theorem C⁺ | For almost all n, F(n) ≥ n + √n − √n·exp(−c(log n)^{1/3−o(1)}) | [paper proof] `erdos-385/theoremC_sqrt_almost_all.md` §6 |
| Theorem G (RH) | For almost all n, √n − (F(n) − n) ≤ n^{1/3+ε} | [paper proof, assumes RH] same file §7 |
| Theorem H (RH) | The n ≤ x with F(n) < n + √n/2 (all exceptions to (i) among them) number ≪ x^{1/2}(log x)^7 | [paper proof, assumes RH] same file §8 |
| Theorem I (RH) | The exceptions to (i) in (X, 2X] lie in polylog many short intervals; one fourth-moment bound would prove (i) | [paper proof, assumes RH] same file §8 |
| Conjecture E | (√n − (F(n) − n))/(n^{1/4} log n) has limit law P(> u) = e^{−2u²} | [conjecture], numerics to 10⁸ |

We could not read M. Tong's Nov 2026 preprint (hexagon:2611.01517), so overlap with it is not ruled out.

### Erdős 377 (supporting computation)
- n = 3160 is the only n in [2, 10^100000] with C(2n,n) coprime to 3·5·7·11. The previous search bound was 10^10000
  (OEIS A151750; Pomerance 2015). [computer-verified] `erdos-377/coprime-1155/RESULT.md`.
  Erdős 377 would imply that the least odd prime factor of C(2n,n) is bounded, a question open since 1975; this is evidence, not a proof.

### Erdős 377 (pointwise, small primes)
- **g(n) = (log n)^{o(1)}**: for every fixed θ > 0 and all large n, C(2n,n) has a prime factor in ((log n)^θ, 2(log n)^θ],
  and in fact about a log 2/log p share of the primes there divide it. g(n) is the least odd prime factor; whether it is
  bounded is the open EGRS 1975 question, which a positive answer to 377 would settle. Previous pointwise methods
  (Mori, Lopez) stop near p ≈ log n, and Lopez's results give (log n)^{1+o(1)}. Method: the top base-p digit of n depends only on {log n/log p},
  which is equidistributed over primes by Vaughan's identity and van der Corput. With constants tracked:
  g(n) ≤ exp((3 log 2 + o(1))·log log n / log log log n), and with Vinogradov's method
  **log g(n) ≪ (log log n)^{2/3}(log log log n)^{1/3}**.
  Uniformly for exp(C(log log n)^{2/3}(log log log n)^{1/3}) ≤ P ≤ log n, exactly (log 2 + o(1))·P/log²P primes in (P, 2P]
  have a top base-p digit of n that is ≥ (p+1)/2, and every one of them divides C(2n,n). Using the second digit when the
  top digit is small: **for each fixed θ, a proportion ≥ cθ² of the primes in ((log n)^θ, 2(log n)^θ] divide C(2n,n)**. [paper proof, unrefereed]
  `erdos-377/small-primes/G_SMALL.md`; preprint (LaTeX) `erdos-377/small-primes/paper/least_prime_factor.tex`.
  377 itself remains open.

### Erdős 175 (largest prime power in C(2n,n))
- **max_p v_p(C(2n,n)) ≫ (log n/log log n)^{1/3}** for all large n. This improves the Erdős–Kolesnik (1999) bound
  (log n)^{1/4−o(1)}. Method: v_p = #{j : {n/p^j} ≥ 1/2}, and every digit position is equidistributed over primes
  p ≈ exp((log n)^{2/3+o(1)}) by Vaughan's identity and Vinogradov's estimate (monomial phases). Whether the maximum is ≫ log n
  remains open. Corollary: every prime signature S occurs as a divisor of C(2n,n) once log n ≫ (max S)³ log max S
  (a question from the #175 forum). [paper proof, unrefereed] `erdos-175/LARGE_VALUATION.md`; also Theorem 4 of the preprint
  `erdos-377/small-primes/paper/least_prime_factor.tex`.

### Erdős 311 / 317
- Hneg ⇒ ¬erdos_311 [Lean-checked], `erdos-311-317/Erdos311_Hneg.lean`.
- Wilson form, layer formulas, same-run lemmas [paper proof], `erdos-311-317/RESULTS.md`.

## Superseded by prior or later work (kept for the record)
- **376/377 counting bound** (`erdos-377/coprime-1155/UPPER_BOUND.md`): #{n < N : C(2n,n) coprime to p_1⋯p_d} ≪_ε N^{max(s−(d−1),0)+ε}.
  We found it independently, but it is already Lemma "slice" in J. Lopez (github.com/Javilop/erdos-377-prime-windows,
  23 Dec 2026), with the same deduction from Corso–Shmerkin (arXiv:2409.04608, Cor. 1.17). Our earlier "no prior source" claim was wrong.
- **377** (found independently, but earlier work has it): our write-up `erdos-377/f_little_o_loglog.md`
  (Theorems 1, 3, 3′, Corollary 3″, Theorem 4′) is superseded by prior work we missed in our first searches:
  - R. Mori, *Almost all primes up to n, in the logarithmic sense, divide the central binomial coefficient*,
    Zenodo doi:10.5281/zenodo.24242760 (v2, 15 Nov 2026): f(n) = o(log log n) and f(n) ≤ 5 log log log n + O(1).
  - ElonSG (15 Dec 2026, comment on issue 2 of github.com/lean4human/L4H-20261214-234919-256D-NondividingPrimeReciprocalsAreUniformlyBounded):
    the primes above log n contribute O(1), giving f(n) ≤ log log log n + O(1).
  - J. Lopez (github.com/Javilop/erdos-377-prime-windows, 23 Dec 2026): the sum over log n < p ≤ n tends to γ₀, and at most
    O_ε(X^ε) integers n ≤ X have f(n) > 1.184 (much stronger than our Theorem 4′).
  - What may still be ours: the conditional Theorem 5 (a digit-independence hypothesis implies 377) and the barrier remark.
    We have not checked these against the papers above. 377 itself remains open.
- **385, Theorems A, B, C:** found independently, but already in Gafni–Tao (arXiv:2508.06463), Aafimalek
  (github.com/Aafimalek/erdos-385-almost-all) and Tong (hexagon:2611.01517). Our Lean proof of B stays in `erdos-385/TheoremB.lean`.
- **551:** OpenAI's preprint *Cycle–clique Ramsey numbers* (25 Sep 2026, github.com/openai/math), linked from
  erdosproblems.com/551, claims the whole conjecture. Our partial work is in `erdos-551/`: a repair of a gap in Case 4.1 of
  Nikiforov's 2005 proof, and the range m ≥ 4n−5. We have stopped working on 551.
- **311/317:** the density-zero results overlap Yi Yu's preprints (Zenodo, Dec 2026).

## Lean axiom check
`#print axioms` on `Erdos385.TheoremB.density_zero`, `density_zero_official`, `Erdos385.TheoremD.main_bound`,
`density_zero_deficit` and `OMA.Erdos311Neg.disproof_of_Hneg` gives only [propext, Classical.choice, Quot.sound].

## Licence
Code: MIT. Text: CC BY 4.0. Reuse with credit to Vemir Michael Ambartsoumean (@terigq365). See `LICENSE`.
