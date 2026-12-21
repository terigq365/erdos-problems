# Erdős problems: work log and results

One folder per problem (`erdos-<number>/`). Every claim carries one of three labels:
**[Lean-checked]**, **[paper proof, unrefereed]**, **[certified computation]** (exact finite check), or **[open / not solved]**.

| Problem | Status here | Folder |
|---|---|---|
| 385 / 430 | Theorems A, B [paper proof, unrefereed; modest, see prior work]; witness lemma and primes-density-zero [Lean-checked]; 385(i) ⇔ 430 (due to Adenwalla); full problem [open] | `erdos-385/` |
| 311 / 317 | Hneg ⇒ ¬311 [Lean-checked]; two-point theorems, density zero, Wilson form, layer and same-run lemmas [paper proof, unrefereed]; checks to 10⁶ [certified computation]; full problems [open] | `erdos-311-317/` (see RESULTS.md) |
| 813 | lower half of the Erdős–Hajnal bounds [paper proof, unrefereed]; upper half [open] | `erdos-813/` |

New problems get a new folder and a new row.

By Vemir Michael Ambartsoumean (@terigq365), working with Claude (Anthropic), an AI model.
All proofs here were developed with AI assistance. Paper proofs are **unrefereed**. Novelty is not established, and some
results may be known folklore. Corrections are welcome.

## Erdős 385 / 430
F(n) = max{m + p(m) : m < n composite}, with p(m) the least prime factor of m.
- **Theorem A:** F(p+1) > p+1 for all but o(π(x)) primes p ≤ x. Every n with F(n) ≤ n has n − 1 prime, so exceptions are o(x/log x).
- **Theorem B:** for every g(n) → ∞ with g = o(log n), F(n) − n ≥ g(n) on a set of density one.
- Data (KNOWN, not ours): the exceptions are OEIS A322293 (Marcus–Israel 2018); others have searched to 10^12. Our search to 2·10^6 just reproduces it.
- The reduction "every bad n is prime + 1" (KNOWN: CKS, comments on Tao's 2024 post). Tao there calls almost-all versions "well within reach" (sketch only).
- Lean: `erdos-385/TheoremB.lean` (in progress; see the blueprint).
- These do **not** solve Erdős 385 or 430, which need every large n.

## Erdős 311 / 317
- `erdos-311-317/two_point_theorem.md`: a density-zero result for the exceptional set (independently also found by others; see notes).

## Scripts
Python/C checks used for the numerics (`scripts/`).
