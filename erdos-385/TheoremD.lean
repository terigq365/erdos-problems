import FormalConjecturesForMathlib
import FormalConjectures.ErdosProblems.«385»
import Mathlib

/-!
# Erdős 385, Theorem D (elementary form)

The deficit `√n − (F n − n)` is at least `n^{1/4}·g(n)` for almost all `n`, for any `g → 0`.
Equivalently `F n ≤ n + √n − n^{1/4}·g(n)` outside a density-zero set. Stated for the official `Erdos385.F`.
-/

open Finset Real Filter Topology

namespace Erdos385.TheoremD

open Erdos385 (F)

lemma bddAbove_set (n : ℕ) : BddAbove {x | ∃ m, m < n ∧ ∃ (_ : m.Composite), m + m.minFac = x} := by
  refine ⟨2 * n, ?_⟩
  rintro x ⟨m, hm, hc, rfl⟩
  have : m.minFac ≤ m := Nat.minFac_le (by have := hc.1; omega)
  omega

/-- `F n` is attained, or `F n = 0`. -/
lemma F_cases (n : ℕ) : F n = 0 ∨ ∃ m, m < n ∧ m.Composite ∧ m + m.minFac = F n := by
  by_cases hne : ({x | ∃ m, m < n ∧ ∃ (_ : m.Composite), m + m.minFac = x} : Set ℕ).Nonempty
  · right
    have hmem := Nat.sSup_mem hne (bddAbove_set n)
    obtain ⟨m, hm, hc, he⟩ := hmem
    exact ⟨m, hm, hc, by rw [he]; rfl⟩
  · left
    rw [Set.not_nonempty_iff_eq_empty] at hne
    show sSup _ = 0
    rw [hne]; exact csSup_empty

/-- **Discrete core.** If `F n + E ≥ n + s + 1` with `s = Nat.sqrt n` and `2E ≤ s`, then
`n = p (p + j) + k` with `p ≤ s`, `j ≤ 4E`, `1 ≤ k ≤ E`. -/
lemma core {n E : ℕ} (hE : 2 * E ≤ Nat.sqrt n) (hF : n + Nat.sqrt n + 1 ≤ F n + E) :
    ∃ p j k, p ≤ Nat.sqrt n ∧ j ≤ 4 * E ∧ 1 ≤ k ∧ k ≤ E ∧ n = p * (p + j) + k := by
  set s := Nat.sqrt n with hs
  rcases F_cases n with h0 | ⟨m, hmn, hc, hmF⟩
  · rw [h0] at hF; omega
  set p := m.minFac with hp
  have hm0 : 0 < m := by have := hc.1; omega
  have hsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hc.2
  have hps : p ≤ s := by
    rw [hs, Nat.le_sqrt']; nlinarith
  have hdvd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨q, hq⟩ := hdvd
  have hp1 : 1 ≤ p := Nat.minFac_pos m
  have hpq : p ≤ q := by
    have : p * p ≤ p * q := by rw [← hq]; nlinarith
    exact Nat.le_of_mul_le_mul_left this hp1
  have hnlt : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  -- p ≥ s + 2 − E
  have hplow : s + 2 ≤ p + E := by omega
  have hj : q - p ≤ 4 * E := by
    by_contra hcon
    push Not at hcon
    have hq' : p + 4 * E + 1 ≤ q := by omega
    have h1 : p * (p + 4 * E + 1) ≤ p * q := Nat.mul_le_mul_left _ hq'
    have h2 : (s + 1) * (s + 1) ≤ p * (p + 4 * E + 1) := by
      have ht : s + 2 - E ≤ p := by omega
      have hmono : (s + 2 - E) * (s + 2 - E + 4 * E + 1) ≤ p * (p + 4 * E + 1) :=
        Nat.mul_le_mul ht (by omega)
      have hkey : (s + 1) * (s + 1) ≤ (s + 2 - E) * (s + 2 - E + 4 * E + 1) := by
        obtain ⟨t, ht'⟩ : ∃ t, s = 2 * E + t := ⟨s - 2 * E, by omega⟩
        have e1 : s + 2 - E = E + t + 2 := by omega
        rw [e1, ht']; nlinarith
      exact le_trans hkey hmono
    have : m < (s + 1) * (s + 1) := lt_trans hmn hnlt
    rw [hq] at this
    omega
  refine ⟨p, q - p, n - m, hps, hj, by omega, by omega, ?_⟩
  have : p + (q - p) = q := by omega
  rw [this, ← hq]; omega

/-- **Counting.** `#{n < x : F n + E ≥ n + √n + 1} ≤ (√x + 1)(4E + 1)E + 4E²` (integer square roots). -/
lemma count_le (x E : ℕ) :
    ((range x).filter (fun n => n + Nat.sqrt n + 1 ≤ F n + E)).card
      ≤ (Nat.sqrt x + 1) * (4 * E + 1) * E + 4 * E ^ 2 := by
  set f : ℕ × ℕ × ℕ → ℕ := fun t => t.1 * (t.1 + t.2.1) + t.2.2
  have hsub : (range x).filter (fun n => n + Nat.sqrt n + 1 ≤ F n + E)
      ⊆ ((range (Nat.sqrt x + 1) ×ˢ range (4 * E + 1) ×ˢ Icc 1 E).image f) ∪ range (4 * E ^ 2) := by
    intro n hn
    rw [mem_filter, mem_range] at hn
    rw [mem_union]
    by_cases hsm : Nat.sqrt n < 2 * E
    · right
      rw [mem_range]
      have := Nat.sqrt_lt'.1 hsm
      nlinarith
    · left
      push Not at hsm
      obtain ⟨p, j, k, hp, hj, hk1, hkE, hn'⟩ := core hsm hn.2
      rw [mem_image]
      refine ⟨(p, j, k), ?_, hn'.symm⟩
      simp only [mem_product, mem_range, mem_Icc]
      refine ⟨?_, by omega, hk1, hkE⟩
      have := Nat.sqrt_le_sqrt (le_of_lt hn.1)
      omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (range (Nat.sqrt x + 1) ×ˢ range (4 * E + 1) ×ˢ Icc 1 E).card + (range (4 * E ^ 2)).card :=
        Nat.add_le_add_right card_image_le _
    _ = _ := by rw [card_product, card_product, card_range, card_range, card_range, Nat.card_Icc, Nat.add_sub_cancel]; ring

/-- The polynomial `g_u(t) = (1+t²)(4u+5t)(u+t) + 4t²(u+t)²`; `x·g_u(x^{-1/4})` dominates the count. -/
def gpoly (u t : ℝ) : ℝ := (1 + t ^ 2) * (4 * u + 5 * t) * (u + t) + 4 * t ^ 2 * (u + t) ^ 2

/-- **Main bound.** For `u > 0`, eventually `#{n < x : n + √n < F n + u n^{1/4}} ≤ 5u²x`. -/
theorem main_bound (u : ℝ) (hu : 0 < u) :
    ∀ᶠ x : ℕ in atTop,
      (((range x).filter (fun n : ℕ => (n : ℝ) + √(n : ℝ) < (F n : ℝ) + u * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ)
        ≤ 5 * u ^ 2 * x := by
  -- t(x) = x^{-1/4} → 0, and g_u is continuous with g_u(0) = 4u² < 5u².
  have ht : Tendsto (fun x : ℕ => ((x : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hgc : Continuous (gpoly u) := by unfold gpoly; fun_prop
  have hg0 : gpoly u 0 = 4 * u ^ 2 := by unfold gpoly; ring
  have hlim := (hgc.tendsto 0).comp ht
  rw [hg0] at hlim
  have hev := hlim.eventually (gt_mem_nhds (show 4 * u ^ 2 < 5 * u ^ 2 by nlinarith))
  filter_upwards [hev, eventually_ge_atTop 1] with x hx hx1
  simp only [Function.comp] at hx
  set y : ℝ := (x : ℝ) ^ (1 / 4 : ℝ) with hy
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  have hypos : 0 < y := Real.rpow_pos_of_pos hxpos _
  have hy4 : y ^ 4 = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hy2 : y ^ 2 = √(x : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]; norm_num
  set E : ℕ := ⌈u * y⌉₊ with hE
  have hEle : (E : ℝ) ≤ u * y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hEge : u * y ≤ E := Nat.le_ceil _
  -- real condition ⇒ integer condition
  have hsub : (range x).filter (fun n : ℕ => (n : ℝ) + √(n : ℝ) < (F n : ℝ) + u * (n : ℝ) ^ (1 / 4 : ℝ))
      ⊆ (range x).filter (fun n => n + Nat.sqrt n + 1 ≤ F n + E) := by
    intro n hn
    rw [mem_filter, mem_range] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have h1 : u * (n : ℝ) ^ (1 / 4 : ℝ) ≤ u * y := by
      apply mul_le_mul_of_nonneg_left _ hu.le
      exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn.1.le) (by norm_num)
    have h2 : ((Nat.sqrt n : ℕ) : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h3 : ((n + Nat.sqrt n : ℕ) : ℝ) < ((F n + E : ℕ) : ℝ) := by push_cast; linarith
    have := (Nat.cast_lt.1 h3)
    omega
  have hc := count_le x E
  have hS : ((Nat.sqrt x : ℕ) : ℝ) ≤ y ^ 2 := by rw [hy2]; exact Real.nat_sqrt_le_real_sqrt
  have hcR : (((range x).filter (fun n => n + Nat.sqrt n + 1 ≤ F n + E)).card : ℝ)
      ≤ ((Nat.sqrt x : ℝ) + 1) * (4 * E + 1) * E + 4 * (E : ℝ) ^ 2 := by exact_mod_cast hc
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hpoly : ((Nat.sqrt x : ℝ) + 1) * (4 * E + 1) * E + 4 * (E : ℝ) ^ 2
      ≤ (y ^ 2 + 1) * (4 * (u * y + 1) + 1) * (u * y + 1) + 4 * (u * y + 1) ^ 2 := by
    have a1 : (Nat.sqrt x : ℝ) + 1 ≤ y ^ 2 + 1 := by linarith
    have a2 : (4 * (E : ℝ) + 1) ≤ 4 * (u * y + 1) + 1 := by linarith
    have a3 : ((Nat.sqrt x : ℝ) + 1) * (4 * E + 1) ≤ (y ^ 2 + 1) * (4 * (u * y + 1) + 1) :=
      mul_le_mul a1 a2 (by positivity) (by positivity)
    have a4 := mul_le_mul a3 hEle hE0 (by positivity)
    have a5 : 4 * (E : ℝ) ^ 2 ≤ 4 * (u * y + 1) ^ 2 := by
      have := pow_le_pow_left₀ hE0 hEle 2; linarith
    linarith
  have hident : (y ^ 2 + 1) * (4 * (u * y + 1) + 1) * (u * y + 1) + 4 * (u * y + 1) ^ 2
      = y ^ 4 * gpoly u y⁻¹ := by
    unfold gpoly; field_simp; ring
  have hfin : y ^ 4 * gpoly u y⁻¹ ≤ 5 * u ^ 2 * x := by
    rw [← hy4]; nlinarith [pow_pos hypos 4]
  calc _ ≤ (((range x).filter (fun n => n + Nat.sqrt n + 1 ≤ F n + E)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ _ := hcR
    _ ≤ _ := hpoly
    _ = _ := hident
    _ ≤ _ := hfin

#print axioms main_bound

/-- **Theorem D (elementary form), fully formalized.** For any `g → 0`, the set of `n` with
`F n > n + √n − g(n)·n^{1/4}` has natural density `0`. That is, the deficit `√n − (F n − n)`
exceeds `g(n)·n^{1/4}` for almost all `n`. -/
theorem density_zero_deficit (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => (((range x).filter (fun n : ℕ =>
      (n : ℝ) + √(n : ℝ) < (F n : ℝ) + g n * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ) / x) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun ε hε => Eventually.of_forall fun x => lt_of_lt_of_le hε (by positivity), ?_⟩
  intro ε hε
  set u : ℝ := min 1 (ε / 20) with hu
  have hu0 : 0 < u := lt_min one_pos (by linarith)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hu2 : u ≤ ε / 20 := min_le_right _ _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds hu0))
  have hNlim : Tendsto (fun x : ℕ => (N : ℝ) / x) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [main_bound u hu0, hNlim.eventually (gt_mem_nhds (half_pos hε)),
    eventually_ge_atTop 1] with x hmain hNx hx1
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  have hsub : (range x).filter (fun n : ℕ =>
      (n : ℝ) + √(n : ℝ) < (F n : ℝ) + g n * (n : ℝ) ^ (1 / 4 : ℝ))
      ⊆ range N ∪ (range x).filter (fun n : ℕ =>
        (n : ℝ) + √(n : ℝ) < (F n : ℝ) + u * (n : ℝ) ^ (1 / 4 : ℝ)) := by
    intro n hn
    rw [mem_filter] at hn
    rw [mem_union, mem_range, mem_filter]
    by_cases hnN : n < N
    · left; exact hnN
    · right
      refine ⟨hn.1, ?_⟩
      have hgn : g n < u := hN n (by omega)
      have hpow : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have : g n * (n : ℝ) ^ (1 / 4 : ℝ) ≤ u * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hgn.le hpow
      linarith [hn.2]
  have hcard : (((range x).filter (fun n : ℕ =>
      (n : ℝ) + √(n : ℝ) < (F n : ℝ) + g n * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ)
      ≤ N + 5 * u ^ 2 * x := by
    have h1 := card_le_card hsub
    have h2 := card_union_le (range N) ((range x).filter (fun n : ℕ =>
        (n : ℝ) + √(n : ℝ) < (F n : ℝ) + u * (n : ℝ) ^ (1 / 4 : ℝ)))
    rw [card_range] at h2
    have h3 : (((range x).filter (fun n : ℕ =>
      (n : ℝ) + √(n : ℝ) < (F n : ℝ) + g n * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ)
        ≤ (N : ℝ) + (((range x).filter (fun n : ℕ =>
        (n : ℝ) + √(n : ℝ) < (F n : ℝ) + u * (n : ℝ) ^ (1 / 4 : ℝ))).card : ℝ) := by
      exact_mod_cast h1.trans h2
    linarith
  have h5u : 5 * u ^ 2 ≤ ε / 4 := by nlinarith
  rw [div_lt_iff₀ hxpos]
  have hN' : (N : ℝ) < ε / 2 * x := by rwa [div_lt_iff₀ hxpos] at hNx
  nlinarith

#print axioms density_zero_deficit

end Erdos385.TheoremD
