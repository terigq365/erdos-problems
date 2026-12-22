# Erdős problems: work log and results

By Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic), an AI model.
All proofs here were developed with AI assistance. Paper proofs are **unrefereed**. Corrections are welcome.

**None of the Erdős problems below is solved here.** These are partial results.

Labels: **[Lean-checked]** (machine-verified, standard axioms only) · **[paper proof, unrefereed]** ·
**[certified computation]** (exact finite check) · **[open]**.
Novelty: **[no prior source found]** means we searched and found none. It is not a claim of priority.
**[known]** means it was reproduced here, and the credit goes to the authors named.

## 1. Possibly new (no prior source found)

### Erdős 385 / 430
F(n) = max{m + p(m) : m < n composite}, where p(m) is the least prime factor of m.
- **Theorem A** [paper proof, unrefereed]: F(p+1) > p+1 for all but o(π(x)) primes p ≤ x.
  So the exceptional n, which all have the form prime + 1, are rare even among those. File: `erdos-385/erdos385_almost_all_primes.md`.
- **Theorem B** [paper proof, unrefereed]: for every g(n) → ∞ with g = o(log n), F(n) − n ≥ g(n) on a set of density one.
  The proof is elementary (CRT, Chebyshev, a second moment).
- **Lean formalization of Theorem B** (in progress) [Lean-checked pieces]: the witness lemma, π(n)/n → 0,
  dyadic prime-sum bounds, CRT counting, exact first and second moments, Cauchy–Schwarz, and the key second-moment
  inequality. File: `erdos-385/TheoremB_progress.lean`. Plan: `erdos-385/theoremB_lean_blueprint.md`.
- Context: Tao (2024 blog comment) expects far stronger almost-all results (F(n) − n ≈ n^{1/2}) to be within reach
  with Huxley/Guth–Maynard methods. He gave a sketch only. Theorems A and B are modest by comparison.

### Erdős 311 / 317
- Hneg ⇒ ¬erdos_311 [Lean-checked]. File: `erdos-311-317/Erdos311_Hneg.lean`.
- Wilson form, layer formulas, same-run lemmas, single-congruence form [paper proof, unrefereed]. See `erdos-311-317/RESULTS.md`.

## 2. Known results, reproduced here (credit to the original authors)
- 385: the exceptions F(n) ≤ n are OEIS A322293 (Marcus–Israel 2018). Others have searched to 10^12 (forum, Sep 2026).
  Our search to 2·10^6 only reproduces this.
- 385: every exceptional n is prime + 1, hence density zero (CKS, comments on Tao's 2024 post).
- 385(i) ⇔ 430 (Sarosh Adenwalla, erdosproblems.com).
- 813: the lower bound h(n) ≫ n^{1/3} is due to Erdős–Hajnal [Er91]. We wrote our own short proof [paper proof, unrefereed],
  in `erdos-813/lower_half.md`, because the original was not available online.
- 311/317: density-zero / two-point results [paper proof, unrefereed], found independently. Similar results appear in
  Yi Yu's preprints (Zenodo, Dec 2026). Checks to 10^6 [certified computation].

## Layout
One folder per problem (`erdos-<number>/`). Computation scripts are in `scripts/`.
