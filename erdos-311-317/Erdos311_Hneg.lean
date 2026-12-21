import FormalConjectures.ErdosProblems.«311»

open Filter Topology

namespace OMA.Erdos311Neg

/-- Refutation route, labelled hypothesis `Hneg`: for every `ε > 0`, `δ(N) ≥ exp(-ε N)` for
infinitely many `N` (equivalently `liminf -log δ(N) / N = 0`). This is the statement Sawin's
forum comment names as the natural route to a negative answer; it is OPEN. -/
def Hneg : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop, Real.exp (-ε * N) ≤ Erdos311.delta N

/-- `Hneg` refutes Erdős 311: a limit `c > 0` would force `δ(N) < exp(-(c/2) N)` eventually. -/
theorem disproof_of_Hneg (h : Hneg) : ¬ (type_of% @Erdos311.erdos_311) := by
  rintro ⟨c, ⟨hc0, -⟩, ht⟩
  have hlt : ∀ᶠ N : ℕ in atTop, c / 2 < -Real.log (Erdos311.delta N) / N :=
    ht.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN, hlo, hN1⟩ :=
    ((h (c / 2) (by linarith)).and_eventually (hlt.and (eventually_ge_atTop 1))).exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpos : 0 < Erdos311.delta N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hlog : -(c / 2) * N ≤ Real.log (Erdos311.delta N) := by
    rw [← Real.log_exp (-(c / 2) * N)]
    exact Real.log_le_log (Real.exp_pos _) hN
  have : -Real.log (Erdos311.delta N) / N ≤ c / 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  linarith

end OMA.Erdos311Neg

#print axioms OMA.Erdos311Neg.disproof_of_Hneg
