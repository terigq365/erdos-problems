# Erdős problems: partial results

By Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic). Developed with AI assistance.
Paper proofs are **unrefereed**; corrections welcome. **No Erdős problem is solved here.**

Labels: **[Lean-checked]** (machine-verified, standard axioms only) · **[paper proof, unrefereed]** ·
**[conjecture]**. "No prior source found" means we searched and found none; it is not a priority claim.

## New results (no prior source found)

### Erdős 377
f(n) = Σ 1/p over primes p ≤ n with p ∤ C(2n, n). Erdős 377 asks whether f is bounded. **That is still open.**

Proven (all [paper proof, unrefereed], in `erdos-377/f_little_o_loglog.md`):
- **Theorem 1.** f(n) = o(log log n). Equivalently, Σ_{p ≤ n, p | C(2n,n)} 1/p = (1 − o(1)) log log n.
  - Erdős–Graham–Ruzsa–Straus (1975) proved f(n) ≤ c log log n with c < 1.
  - Tao (erdosproblems.com forum, 2025) called the o(log log n) statement doable.
- **Theorem 3′.** For every η > 0, f(n) = Σ_{p ≤ (log n)^{1+η}, p ∤ C(2n,n)} 1/p + O_η(1). Hence f(n) ≤ log log log n + O(1).
  (Theorem 3 is the case p ≤ (log n)².)
- **Corollary 3″.** f(n) = Σ_{p ≤ log n, p ∤ C(2n,n)} 1/p + O(1). So 377 is exactly a question about the primes p ≤ log n.
- **Theorem 4′.** For every ε > 0 there is C(ε) with #{n ≤ x : f(n) > C(ε)} ≤ x^{1 − (log 2 − ε)/log log x} (Theorem 4 had exponent 0.2).
- Theorems 3′, 3 and 4 use van der Corput's q-th derivative test with q growing. The constants are uniform in q by Arias de Reyna's explicit version (arXiv:2407.02094, Corollary 25: absolute constant ≤ 10.016 for d ≥ 4).

Conditional:
- **Theorem 5.** 377 follows from a strong multi-base digit-independence bound (H) for about 10 log P bases near P ≤ (log N)². (H) is open and is about as strong as Pomerance-type finiteness. *Corrected 2026-12-27:* the first version of (H) counted all n ≤ N and was false (n = 1 is a counterexample). It now counts n ∈ (N/2, N], which is all the proof uses.

Where the barrier is:
- 377 implies open finiteness statements of Pomerance's type, e.g. "only finitely many n have C(2n,n) coprime to 3·5·7·11".
- Below p ≈ log n, no digit of n is a smooth function of p. So exponential-sum methods cannot reach the remaining primes.

Method: the top base-p digits of n (Kummer), a Selberg upper-bound sieve with Beurling–Selberg weights, and van der Corput
bounds on exponential sums over integers.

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

### Erdős 311 / 317
- Hneg ⇒ ¬erdos_311 [Lean-checked], `erdos-311-317/Erdos311_Hneg.lean`.
- Wilson form, layer formulas, same-run lemmas [paper proof], `erdos-311-317/RESULTS.md`.

## Superseded by prior or later work (kept for the record)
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
