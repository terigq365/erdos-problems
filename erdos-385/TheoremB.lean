import FormalConjecturesForMathlib
import Mathlib

open Filter Topology

namespace Erdos385.TheoremB

/-- Same definition as `Erdos385.F` in formal-conjectures. -/
noncomputable def F (n : ℕ) : ℕ := sSup {m + m.minFac | (m < n) (_ : m.Composite)}

/-- The set defining `F n` is bounded above (by `2 * n`). -/
lemma bddAbove_set (n : ℕ) : BddAbove {x | ∃ m, m < n ∧ ∃ (_ : m.Composite), m + m.minFac = x} := by
  refine ⟨2 * n, ?_⟩
  rintro x ⟨m, hm, hc, rfl⟩
  have : m.minFac ≤ m := Nat.minFac_le (by have := hc.1; omega)
  omega

/-- **Witness lemma.** A composite `m < n` with `n - m + K ≤ minFac m` gives `n + K ≤ F n`. -/
lemma le_F_of_witness {n m K : ℕ} (hm : m < n) (hc : m.Composite) (hK : n - m + K ≤ m.minFac) :
    n + K ≤ F n := by
  have h : m + m.minFac ≤ F n := le_csSup (bddAbove_set n) ⟨m, hm, hc, rfl⟩
  omega

/-- Theorem B, fixed-`K` form: for every `K`, the set of `n` with `F n < n + K` has natural density `0`.
(Equivalent to: `F n - n → ∞` along a set of density one.) -/
theorem density_zero (K : ℕ) :
    Tendsto (fun x : ℕ => ((((Finset.range x).filter (fun n => F n < n + K)).card : ℝ) / x))
      atTop (𝓝 0) := by
  sorry

end Erdos385.TheoremB
