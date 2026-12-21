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

/-- Primes in `(2^a, 2^b]`. -/
def primesBetween (a b : ℕ) : Finset ℕ := (Nat.primesLE (2 ^ b)).filter (fun p => 2 ^ a < p)

/-- **L2c.** For `a ≥ 1`: `∑_{2^a < p ≤ 2^b} 1/p ≤ ∑_{a ≤ j < b} 4/j`. -/
lemma sum_inv_primesBetween_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ p ∈ primesBetween a b, (1 : ℝ) / p ≤ ∑ j ∈ Ico a b, (4 : ℝ) / j := by
  induction b with
  | zero =>
    have hempty : primesBetween a 0 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      simp only [primesBetween, mem_filter, Nat.mem_primesLE] at hp
      have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      simp at hp; omega
    rw [hempty, sum_empty]
    exact sum_nonneg fun j _ => by positivity
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hsub : primesBetween a (b + 1) ⊆ primesBetween a b ∪ block b := by
        intro p hp
        simp only [primesBetween, block, mem_filter, Nat.mem_primesLE, mem_union] at hp ⊢
        by_cases h : p ≤ 2 ^ b
        · left; exact ⟨⟨h, hp.1.2⟩, hp.2⟩
        · right; exact ⟨hp.1, by omega⟩
      calc ∑ p ∈ primesBetween a (b + 1), (1 : ℝ) / p
          ≤ ∑ p ∈ primesBetween a b ∪ block b, (1 : ℝ) / p :=
            sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
        _ ≤ ∑ p ∈ primesBetween a b, (1 : ℝ) / p + ∑ p ∈ block b, (1 : ℝ) / p := by
            rw [← sum_union_inter]
            have : 0 ≤ ∑ p ∈ primesBetween a b ∩ block b, (1 : ℝ) / p :=
              sum_nonneg fun p _ => by positivity
            linarith
        _ ≤ ∑ j ∈ Ico a b, (4 : ℝ) / j + 4 / b := by
            gcongr
            exact sum_inv_block_le (by omega)
        _ = ∑ j ∈ Ico a (b + 1), (4 : ℝ) / j := by
            rw [sum_Ico_succ_top hab]
    · have hempty : primesBetween a (b + 1) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        simp only [primesBetween, mem_filter, Nat.mem_primesLE] at hp
        have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [hempty, sum_empty]
      exact sum_nonneg fun j _ => by positivity

end Erdos385.TheoremB
