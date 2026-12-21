import Mathlib

open Finset Real Chebyshev Filter Topology

namespace Erdos385.TheoremB

/-- Primes in the dyadic block `(2^j, 2^(j+1)]`. -/
def block (j : ℕ) : Finset ℕ := (Nat.primesLE (2 ^ (j + 1))).filter (fun p => 2 ^ j < p)

/-- **L2a.** `#block j · (j · log 2) ≤ log 4 · 2^(j+1)` (from `θ x ≤ x log 4`). -/
lemma card_block_mul_le (j : ℕ) :
    ((block j).card : ℝ) * (j * Real.log 2) ≤ Real.log 4 * 2 ^ (j + 1) := by
  calc ((block j).card : ℝ) * (j * Real.log 2)
      = ∑ p ∈ block j, Real.log ((2 : ℝ) ^ j) := by
        rw [sum_const, nsmul_eq_mul, Real.log_pow]
    _ ≤ ∑ p ∈ block j, Real.log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        simp only [block, mem_filter] at hp
        apply Real.log_le_log (by positivity)
        exact_mod_cast hp.2.le
    _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (j + 1)), Real.log (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_lt.le)
    _ = θ ((2 ^ (j + 1) : ℕ) : ℝ) := (theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ) := theta_le_log4_mul_x (by positivity)
    _ = Real.log 4 * 2 ^ (j + 1) := by push_cast; ring

/-- **L2b.** For `j ≥ 1`, the reciprocals of the primes in block `j` sum to at most `4 / j`. -/
lemma sum_inv_block_le {j : ℕ} (hj : 1 ≤ j) :
    ∑ p ∈ block j, (1 : ℝ) / p ≤ 4 / j := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  -- each term is at most 1/2^j
  have hterm : ∑ p ∈ block j, (1 : ℝ) / p ≤ (block j).card * (1 / 2 ^ j) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    simp only [block, mem_filter] at hp
    apply one_div_le_one_div_of_le h2j
    exact_mod_cast hp.2.le
  have hc := card_block_mul_le j
  rw [hl4] at hc
  -- card ≤ 4·2^j / j
  have hcard : ((block j).card : ℝ) ≤ 4 * 2 ^ j / j := by
    rw [le_div_iff₀ (by linarith)]
    have : ((block j).card : ℝ) * j * Real.log 2 ≤ 4 * 2 ^ j * Real.log 2 := by
      calc ((block j).card : ℝ) * j * Real.log 2 = ((block j).card : ℝ) * (j * Real.log 2) := by ring
        _ ≤ 2 * Real.log 2 * 2 ^ (j + 1) := hc
        _ = 4 * 2 ^ j * Real.log 2 := by ring
    nlinarith
  calc ∑ p ∈ block j, (1 : ℝ) / p ≤ (block j).card * (1 / 2 ^ j) := hterm
    _ ≤ (4 * 2 ^ j / j) * (1 / 2 ^ j) := by gcongr
    _ = 4 / j := by field_simp

end Erdos385.TheoremB
