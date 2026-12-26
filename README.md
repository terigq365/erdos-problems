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

> **Priority correction (2026-12-22).** A later literature check found prior work that we had missed. Credit goes to it:
> - **Theorem A is superseded.** Gafni–Tao, *Rough numbers between consecutive primes*, arXiv:2508.06463 (Aug 2025),
>   Thm 1.1, already gives O(X/log²X) exceptions to 385(i), which is stronger.
> - **Theorem B is prior work.** Aafimalek, github.com/Aafimalek/erdos-385-almost-all (26 Nov 2026), proves it in Lean,
>   for thresholds T(X) = o(log X) too.
> - **Theorem C is prior work.** M. Tong, *Erdős problems #385 and #463 for almost all integers*, preprint (Nov 2026),
>   hexagon:2611.01517, Thm 1.1. As described in the Aafimalek note (we could not open the preprint), it proves an overlapping
>   square-root estimate with margin 1 − (log n)^{−κ} and O(X(log X)^{−A}) exceptions. The Aafimalek note,
>   Theorem 5, has a Lean proof of the density-zero form.
> Our proofs of A, B and C were found independently, but they are **not new**.
> For C⁺, D, F, F′, G and H we found no prior source. We checked the Aafimalek note, its references and Gafni–Tao.
> We could not read Tong's preprint directly, so overlap with it is not ruled out.
F(n) = max{m + p(m) : m < n composite}, where p(m) is the least prime factor of m.
- **Theorem A** [paper proof, unrefereed]: F(p+1) > p+1 for all but o(π(x)) primes p ≤ x.
  So the exceptional n, which all have the form prime + 1, are rare even among those. File: `erdos-385/erdos385_almost_all_primes.md`.
- **Theorem B** [paper proof; its fixed-K form is Lean-checked, see below]: for every g(n) → ∞ with g = o(log n),
  F(n) − n ≥ g(n) on a set of density one. Lean checks the fixed-K form: for each K, F(n) ≥ n + K on a set of density one.
  The proof is elementary (CRT, Chebyshev, a second moment).
- **Theorem B is fully formalized in Lean** [Lean-checked]: `Erdos385.TheoremB.density_zero (K)` says that for every K,
  {n : F n < n + K} has natural density 0. No `sorry`; it depends only on the standard axioms
  (propext, Classical.choice, Quot.sound). It is about 1,200 lines, built on Mathlib's Chebyshev bound θ(x) ≤ x·log 4.
  File: `erdos-385/TheoremB.lean`. `density_zero_official` states it for `Erdos385.F` from google-deepmind/formal-conjectures
  (Lean checks `F = Erdos385.F` by `rfl`). To check it, put the file in a formal-conjectures checkout and run `lake env lean`.
  Note: this is a density-one result. Erdős 385(i) and 385(ii) for all large n remain open.
- **Theorem C** [paper proof, unrefereed]: for every η > 0, F(n) ≥ n + (1−η)√n for all n ≤ x outside a set of size
  ≪ x/(log x)^A. Since F(n) < n + √n always, this gives F(n) − n ~ √n for almost all n. It sharpens Tao's 2024 suggestion
  (n^{1/2−o(1)}), and proves the Erdős–Eggleton–Selfridge bound (`erdos_385.variants.lb`, open for all n) for almost all n. The proof uses standard analytic inputs: the Matomäki–Radziwiłł Parseval bound, the mean value
  theorem, and the Vinogradov–Korobov region. File: `erdos-385/theoremC_sqrt_almost_all.md`. Numerics: `scripts/sqrtcheck.py`.
- **Theorem F** [paper proof, unrefereed]: for every ε > 0, a positive proportion of n have F(n) ≥ n + √n − n^{1/4+ε}.
  With Theorem D, this shows the exponent 1/4 is sharp. The method is a second moment plus a 4-dimensional Selberg sieve.
  See `erdos-385/theoremD_second_order.md`.
- **Theorem F′** [paper proof, unrefereed]: a positive proportion of n have F(n) ≥ n + √n − U·n^{1/4} log n.
  With Theorem D, the deficit is ≍ n^{1/4} log n on a positive proportion, the scale of Conjecture E.
- **Theorem C⁺** [paper proof, unrefereed]: quantitative Theorem C. For almost all n, F(n) ≥ n + √n − √n·exp(−c(log n)^{1/3−o(1)}).
  It also explains why power savings need a new decomposition. See §6 of `erdos-385/theoremC_sqrt_almost_all.md`.
- **Theorem G** [paper proof, unrefereed; uses RH]: d(n) ≤ n^{1/3+ε} for almost all n. More generally, a zero-free strip
  β ≤ 1 − θ gives d(n) ≤ n^{1/2−δ/2} for every δ < 2θ/3. RH was announced as proved in Nov 2026 (Alpöge with Claude;
  Lean-verified, not yet human-refereed). Taking that as input, n^{1/4−ε} ≤ d(n) ≤ n^{1/3+ε} for almost all n. See §7 of the Theorem C file,
  which also explains what blocks an unconditional version: possible clusters of zeros near the 1-line.
- **Theorem H** [paper proof, unrefereed; uses RH]: the n ≤ x with F(n) < n + √n/2, which include every exception to
  385(i), number ≪ x^{1/2}(log x)^7. This is a power saving over the previous ≤ π(x). It does not settle 385(i),
  which needs finitely many exceptions (a parity-type statement, per Tao 2024). See §8 of the Theorem C file.
- **Theorem I + reduction** [paper proof, unrefereed; uses RH]: the exceptions to 385(i) in (X, 2X] lie in polylog
  many intervals of length ≈ √X/log²X. A polylog saving in one fourth-moment bound would prove 385(i) outright.
  Numerics to 10^10 (`erdos-385/witness_numerics.md`): the witness count is underdispersed with a Gaussian-like
  tail. That predicts finitely many exceptions, all of them already known (≤ 267,680).
- **Theorem D, elementary form, is fully formalized in Lean** [Lean-checked]: `Erdos385.TheoremD.density_zero_deficit`.
  For any g(n) → 0, the set {n : F n > n + √n − g(n)·n^{1/4}} has natural density 0, for the official `Erdos385.F`.
  No `sorry`; axioms propext, Classical.choice, Quot.sound. File: `erdos-385/TheoremD.lean`, about 200 lines.
- **Theorem D, sharp form** [paper proof, unrefereed; uses a standard sieve bound]: the deficit d(n) = √n − (F(n) − n) satisfies
  #{n ≤ x : d(n) ≤ u n^{1/4} log n} ≪ u²x. So F(n) ≤ n + √n − n^{1/4−o(1)} for almost all n.
  **Conjecture E** [conjecture, numerics to 10^8]: d(n)/(n^{1/4} log n) has the limit law P(> u) = e^{−2u²} (Rayleigh).
  File: `erdos-385/theoremD_second_order.md`. Scripts: `scripts/deficit.py`, `scripts/rayleigh.py`.
- Context: Tao (2024 blog comment) sketched F(n) = n + n^{1/2−o(1)} for almost all n. Theorem C proves a sharper form,
  but only on paper so far. Theorems A–C are all almost-all results: 385(i) and (ii) for every large n are still open.

### Erdős 551 (cycle-complete Ramsey numbers)
- **Repair of a published proof** [paper proof, unrefereed; no prior source found].
  - **The gap.** In V. Nikiforov's proof that R(C_m, K_n) = (m−1)(n−1)+1 for m ≥ 4n+2 (CPC 2005; arXiv:math/0404501v1), one inequality in Case 4.1 does not follow from the bounds it cites. Case 4 also skips a bridge end block.
  - **The fix.** We prove a short-path lemma for "saws" and close the bridge case. Together these restore the theorem for all n ≥ 8.
  - **Checks.** The lemma's claims match exact path counts: 382,019 orders tested, 0 violations.
  - **Caveat.** We have not seen the journal version, which may already fix this.
  - **Files.** `erdos-551/nikiforov_case41_repair.md`; code in `erdos-551/code/`.
- **Extended range** [paper proof, unrefereed; no prior source found]. R(C_m, K_n) = (m−1)(n−1)+1 for all n ≥ 8 and m ≥ 4n−5, improving Nikiforov's m ≥ 4n+2.
  - **Method.** It combines new path-order lemmas for saws with exact constants in Nikiforov's case analysis. It also uses a new, sharper proof of his Lemma le1.3 (cycles of all orders from 4r−1 instead of 4r), which is the only remaining obstacle.
  - **For K₈** this gives R(C_m, K_8) = 7m−6 for every m ≥ 20. The cases m = 20 … 26 also use finite lemmas verified by exhaustive computer enumeration (including an exact path-order search), and new proofs that saws with α ≤ r contain C_{4r−2} (r ≥ 3), C_{4r−3} (r ≥ 7), C_{4r−4} (r ≥ 6) and, for r = 7, C₂₃, C₂₂, C₂₁ and C₂₀ (finite case checks), a new treatment of the tight cases of Case 4.1, a direct argument for saws with t = 0 and p − 2k = r (Lemma F), plus a one-unit sharpening of Nikiforov's Collating Lemma.
  - **Checks.** Each path construction is checked against exact path counts, and every case inequality by an exhaustive parameter script.
  - **File.** `erdos-551/cycle_complete_4n_minus_5.md`.
- **What is left for K₈.** As far as we found, the n = 8 case of 551 is open only for 16 ≤ m ≤ 19. Known: m = 8, 9 and 10–15 (Jaradat et al. 2007, 2011; Baniabedalruhman 2023), and m ≥ 20 (above). Update 2026-12-26: an OpenAI preprint (September 25, 2026, github.com/openai/math), linked from erdosproblems.com/551, claims the whole conjecture (computer-assisted, unrefereed as far as we know). If correct, it supersedes our K₈ work, which stays here as an independent partial check.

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

## Lean axiom check
Re-run on 2026-12-23 with `#print axioms` on the files as stored here: `Erdos385.TheoremB.density_zero`, `density_zero_official`,
`Erdos385.TheoremD.main_bound`, `density_zero_deficit` and `OMA.Erdos311Neg.disproof_of_Hneg` each depend only on
[propext, Classical.choice, Quot.sound]. No `sorryAx`, no custom axioms.

## Layout
One folder per problem (`erdos-<number>/`). Computation scripts are in `scripts/`.

## Licence
Code (Lean files, scripts): MIT. Mathematical write-ups and other text: CC BY 4.0. Anyone may reuse and build on this
work with credit to Vemir Michael Ambartsoumean (@terigq365). See `LICENSE`. This covers all present and future contents.
