import Mathlib

open Finset Real Chebyshev Filter Topology

namespace Erdos385.TheoremB

/-- Primes above `√n` are few: their count times `log (√n + 1)` is at most `θ n ≤ n log 4`. -/
lemma card_large_primes_mul_log_le (n : ℕ) :
    (((Nat.primesLE n).filter (fun p => Nat.sqrt n < p)).card : ℝ) * Real.log (Nat.sqrt n + 1)
      ≤ Real.log 4 * n := by
  set s := Nat.sqrt n
  calc (((Nat.primesLE n).filter (fun p => s < p)).card : ℝ) * Real.log (s + 1)
      = ∑ p ∈ (Nat.primesLE n).filter (fun p => s < p), Real.log ((s : ℝ) + 1) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ (Nat.primesLE n).filter (fun p => s < p), Real.log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        rw [mem_filter] at hp
        apply Real.log_le_log (by positivity)
        exact_mod_cast (show s + 1 ≤ p by omega)
    _ ≤ ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_lt.le)
    _ = θ n := (theta_eq_sum_primesLE_log n).symm
    _ ≤ Real.log 4 * n := theta_le_log4_mul_x (by positivity)

/-- Chebyshev-type bound: `π n ≤ √n + 1 + n log 4 / log (√n + 1)`. -/
lemma primeCounting_le (n : ℕ) :
    (Nat.primeCounting n : ℝ) ≤ (Nat.sqrt n + 1) + Real.log 4 * n / Real.log (Nat.sqrt n + 1) := by
  set s := Nat.sqrt n
  have hsplit : (Nat.primesLE n).card ≤ ((Nat.primesLE n).filter (fun p => ¬ s < p)).card
      + ((Nat.primesLE n).filter (fun p => s < p)).card := by
    rw [add_comm, card_filter_add_card_filter_not]
  have hsmall : ((Nat.primesLE n).filter (fun p => ¬ s < p)).card ≤ s + 1 := by
    calc _ ≤ (range (s + 1)).card := by
          apply card_le_card
          intro p hp
          rw [mem_filter] at hp
          rw [mem_range]; omega
      _ = s + 1 := card_range _
  rw [← Nat.primesLE_card_eq_primeCounting]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.primesLE]
    positivity
  have hlog : 0 < Real.log ((s : ℝ) + 1) := by
    apply Real.log_pos
    have : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
    have : (1 : ℝ) ≤ s := by exact_mod_cast this
    linarith
  have hbig := card_large_primes_mul_log_le n
  have hbig' : (((Nat.primesLE n).filter (fun p => s < p)).card : ℝ)
      ≤ Real.log 4 * n / Real.log ((s : ℝ) + 1) := by
    rw [le_div_iff₀ hlog]; exact hbig
  have h1 : ((Nat.primesLE n).card : ℝ) ≤ (((Nat.primesLE n).filter (fun p => ¬ s < p)).card : ℝ)
      + (((Nat.primesLE n).filter (fun p => s < p)).card : ℝ) := by exact_mod_cast hsplit
  have h2 : (((Nat.primesLE n).filter (fun p => ¬ s < p)).card : ℝ) ≤ (s : ℝ) + 1 := by
    exact_mod_cast hsmall
  linarith

lemma tendsto_sqrt_atTop : Tendsto (fun n : ℕ => ((Nat.sqrt n : ℕ) : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩

/-- **L8.** The primes have natural density zero: `π n / n → 0`. -/
theorem tendsto_primeCounting_div : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (𝓝 0) := by
  -- upper envelope g(t) = 2/t + log 4 / log (t+1), evaluated at t = √n
  have hg : Tendsto (fun t : ℝ => 2 / t + Real.log 4 / Real.log (t + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.log 4 / Real.log (t + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
    simpa using h1.add h2
  have hcomp := hg.comp tendsto_sqrt_atTop
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hcomp
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  set s := Nat.sqrt n
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hss : s * s ≤ n := Nat.sqrt_le n
  have hnR : ((s : ℝ) * s) ≤ n := by exact_mod_cast hss
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log ((s : ℝ) + 1) := Real.log_pos (by linarith)
  have hb := primeCounting_le n
  rw [div_le_iff₀ hnpos]
  -- π n ≤ (s+1) + log4·n/log(s+1) ≤ (2/s)·n + (log4/log(s+1))·n
  have e1 : ((s : ℝ) + 1) ≤ 2 / s * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have e2 : Real.log 4 * n / Real.log ((s : ℝ) + 1) = Real.log 4 / Real.log ((s : ℝ) + 1) * n := by
    ring
  nlinarith [e1, e2, hb]

end Erdos385.TheoremB
#print axioms Erdos385.TheoremB.tendsto_primeCounting_div
