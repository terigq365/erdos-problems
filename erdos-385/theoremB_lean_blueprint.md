# Lean blueprint: Theorem B (Erdős 385, almost-all form of part (ii))

> **Prior work:** Theorem B was already proved in Lean by Aafimalek (github.com/Aafimalek/erdos-385-almost-all, Nov 2026). This blueprint is an independent proof; we claim no priority.

File: erdos-385/TheoremB_progress.lean (one file, no sorry, compiles against Mathlib + formal-conjectures).
Target: `density_zero (K) : density {n | F n < n + K} = 0`.

## Done (compiles, no sorry)
- L0 `bddAbove_set`: the set defining F(n) is bounded by 2n.
- L1 `le_F_of_witness`: m < n composite with n − m + K ≤ minFac m ⇒ n + K ≤ F n.
- L8 `tendsto_primeCounting_div`: π(n)/n → 0 (file L8.lean). Proved from Mathlib's θ(x) ≤ x·log 4 via
  π(n) ≤ √n + 1 + n·log 4/log(√n + 1). Standard axioms only (propext, Classical.choice, Quot.sound).
- L2a/L2b `card_block_mul_le`, `sum_inv_block_le` (file L2.lean): the primes in (2^j, 2^{j+1}] number ≤ 4·2^j/j, and
  their reciprocals sum to ≤ 4/j. Still to do for L2: sum the blocks and turn the sum into the product bound.
- L2c `sum_inv_primesBetween_le`: Σ_{2^a<p≤2^b} 1/p ≤ Σ_{a≤j<b} 4/j.
- L3a/L3b `crt_card`, `crt_card_prod` (file L3.lean): CRT counting over a finite set of primes.
- L4 `sum_Y`: Σ_{n<P} Y(n) = |D|·∏(q−1), exact.
- L5 `sum_Y_sq`: exact second moment, with per-prime count `card_filter_ne_ne` (q−1 or q−2).
- L6 `sq_sum_le_card_pos_mul`: (ΣY)² ≤ #{Y>0}·ΣY² (Cauchy–Schwarz).
- L7a `offdiag_bound`, L7b `card_Y_zero_le` (key inequality), L7c `card_common_le`.
- L8a `crt_card_rel` (CRT, relation form), L8b/L8c periodic counting.

## Remaining lemmas (in proof order)
- L2 Prime sums by dyadic blocks: from Mathlib `theta_le_log4_mul_x`, the primes in (2^j, 2^{j+1}] number ≤ 4·2^j/j.
  Hence Σ_{z<q≤Y} 1/q ≤ 4·log₂(log Y/log z) + 4, and ∏_{z<q≤Y}(1 − 1/q) ≥ c·(log z/log Y)^{C}.
  This replaces Mertens, which Mathlib lacks.
- L3 CRT counting: for P = ∏ of a finite set S of primes, and forbidden residue sets R_q ⊆ ZMod q,
  #{n ∈ [0,P) : n mod q ∉ R_q ∀q} = ∏_q (q − |R_q|). Use `ZMod.prodEquivPi` / Chinese remainder.
- L4 First moment: Σ_{n mod P} Y(n) = Σ_n Σ_{d∈K_n} ∏ ..., via L3 with |R_q| ≤ 1.
- L5 Second moment: Σ_n Y(n)² ≤ Σ_n Y(n) + (1+ε)·(Σ_n Y(n))²/P, via L3 with |R_q| ∈ {1,2} and the
  bound ω_{>z}(Δ) ≤ log y/log z.
- L6 Chebyshev/Paley–Zygmund over residues: #{n mod P : Y(n)=0} ≤ P·(1/E + ε).
- L7 Periodicity ⇒ density: a set periodic mod P has density equal to its proportion of residues.
- L9 Assembly: for y ≥ K, the bad set ⊆ {no rough survivor} ∪ ⋃_{d≤y}(primes + d). Its upper density is
  ≤ 1/E(y) + ε(y) → 0.

Effort estimate: roughly 1,500–3,000 Lean lines, i.e. multiple sessions. L3 and L5 are the heaviest.
Not an Erdős-problem solution: it is a machine-checked partial result toward 385(ii).

## Done since
- L9a `prod_one_sub_inv_ge` (product lower bound) and `sum_Ico_inv_le` (crude harmonic bound, enough here).
- L9b `witness_of_rough`, L9c `rough_of_conditions` (local step).

## Remaining (updated)
3. Parameters by one integer a: z = 2^a, b = 3·2^a, y = 2^{b−1}, Q = primorial(2^a) ≤ 4^{2^a}, D_r = {r' + Q(j+1) : j < 2^{2^a−2}}.
   Show 1/μ(a) + ρ(a) − 1 → 0.
4. Assembly: bad set ⊆ periodic set (L8a + L7b) ∪ prime shifts (L8) ∪ finite set; then the density limit.
