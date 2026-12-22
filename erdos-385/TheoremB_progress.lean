import FormalConjecturesForMathlib
import Mathlib

/-!
# Erdős 385, Theorem B (almost-all form), Lean formalization in progress.
F(n) = max{m + minFac m : m < n composite}. Goal: for each K, {n : F n < n + K} has density 0.
-/

open Finset Real Chebyshev Filter Topology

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


/-- **L3a (CRT counting, two moduli).** For coprime nonzero `a, b`, counting `n < a*b` by the residues
`n % a`, `n % b` factors as a product. -/
lemma crt_card {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (co : a.Coprime b)
    (f g : ℕ → Prop) [DecidablePred f] [DecidablePred g] :
    ((range (a * b)).filter (fun n => f (n % a) ∧ g (n % b))).card
      = ((range a).filter f).card * ((range b).filter g).card := by
  rw [← card_product]
  apply card_nbij' (fun n => (n % a, n % b)) (fun x => (Nat.chineseRemainder co x.1 x.2 : ℕ))
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hn ⊢
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero ha), hn.2.1⟩, ⟨Nat.mod_lt _ (Nat.pos_of_ne_zero hb), hn.2.2⟩⟩
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, coe_product, Set.mem_prod] at hx ⊢
    have h1 : (Nat.chineseRemainder co x.1 x.2 : ℕ) % a = x.1 := by
      rw [(Nat.chineseRemainder co x.1 x.2).prop.1, Nat.mod_eq_of_lt hx.1.1]
    have h2 : (Nat.chineseRemainder co x.1 x.2 : ℕ) % b = x.2 := by
      rw [(Nat.chineseRemainder co x.1 x.2).prop.2, Nat.mod_eq_of_lt hx.2.1]
    refine ⟨Nat.chineseRemainder_lt_mul co _ _ ha hb, ?_, ?_⟩
    · rw [h1]; exact hx.1.2
    · rw [h2]; exact hx.2.2
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    have hu := Nat.chineseRemainder_modEq_unique co (z := n) (Nat.mod_modEq n a).symm (Nat.mod_modEq n b).symm
    have hlt := Nat.chineseRemainder_lt_mul co (n % a) (n % b) ha hb
    unfold Nat.ModEq at hu
    rw [Nat.mod_eq_of_lt hn.1, Nat.mod_eq_of_lt hlt] at hu
    exact hu.symm
  · intro x hx
    simp only [coe_product, Set.mem_prod, coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    ext
    · show (Nat.chineseRemainder co x.1 x.2 : ℕ) % a = x.1
      rw [(Nat.chineseRemainder co x.1 x.2).prop.1, Nat.mod_eq_of_lt hx.1.1]
    · show (Nat.chineseRemainder co x.1 x.2 : ℕ) % b = x.2
      rw [(Nat.chineseRemainder co x.1 x.2).prop.2, Nat.mod_eq_of_lt hx.2.1]

/-- **L3b (CRT counting, a finite set of primes).** With `P = ∏_{q ∈ S} q`, the number of `n < P` whose
residues satisfy a condition `f q (n % q)` at every `q ∈ S` is `∏_{q ∈ S} #{r < q : f q r}`. -/
lemma crt_card_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℕ → Prop) [∀ q, DecidablePred (f q)] :
    ((range (∏ q ∈ S, q)).filter (fun n => ∀ q ∈ S, f q (n % q))).card
      = ∏ q ∈ S, ((range q).filter (f q)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    have hqp : q.Prime := hS q (mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hP0 : (∏ r ∈ S, r) ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (hS' r hr).ne_zero
    have co : q.Coprime (∏ r ∈ S, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact (Nat.coprime_primes hqp (hS' r hr)).mpr (fun h => hq (h ▸ hr))
    rw [prod_insert hq, prod_insert hq, ← ih hS']
    have hfilt : (range (q * ∏ r ∈ S, r)).filter (fun n => ∀ q' ∈ insert q S, f q' (n % q'))
        = (range (q * ∏ r ∈ S, r)).filter
            (fun n => f q (n % q) ∧ (fun m => ∀ q' ∈ S, f q' (m % q')) (n % ∏ r ∈ S, r)) := by
      apply filter_congr
      intro n _
      simp only [forall_mem_insert]
      apply and_congr_right
      intro _
      apply forall₂_congr
      intro q' hq'
      rw [Nat.mod_mod_of_dvd n (dvd_prod_of_mem _ hq')]
    rw [hfilt]
    convert crt_card hqp.ne_zero hP0 co (f q) (fun m => ∀ q' ∈ S, f q' (m % q')) using 1

/-- `Y S D n`: the number of shifts `d ∈ D` such that `n − d` (mod each `q ∈ S`) avoids `0`,
i.e. `n % q ≠ d % q` for all `q ∈ S`. -/
def Y (S D : Finset ℕ) (n : ℕ) : ℕ := (D.filter (fun d => ∀ q ∈ S, n % q ≠ d % q)).card

lemma card_filter_ne_mod {q : ℕ} (hq : 0 < q) (d : ℕ) :
    ((range q).filter (fun r => r ≠ d % q)).card = q - 1 := by
  rw [filter_ne', card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ hq)), card_range]

/-- **L4 (first moment, exact).** `∑_{n < P} Y(n) = |D| · ∏_{q ∈ S} (q − 1)`. -/
lemma sum_Y (S D : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ n ∈ range (∏ q ∈ S, q), Y S D n = D.card * ∏ q ∈ S, (q - 1) := by
  simp only [Y, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  have : ∀ d ∈ D, (∑ n ∈ range (∏ q ∈ S, q), if ∀ q ∈ S, n % q ≠ d % q then 1 else 0)
      = ∏ q ∈ S, (q - 1) := by
    intro d _
    rw [← sum_filter, ← card_eq_sum_ones, crt_card_prod S hS (fun q r => r ≠ d % q)]
    apply prod_congr rfl
    intro q hq
    exact card_filter_ne_mod (hS q hq).pos d
  rw [sum_congr rfl this, sum_const, smul_eq_mul, card_eq_sum_ones]

/-- **L5 (second moment, exact).**
`∑_{n < P} Y(n)² = ∑_{d, d' ∈ D} ∏_{q ∈ S} #{r < q : r ≠ d % q ∧ r ≠ d' % q}`. -/
lemma sum_Y_sq (S D : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∑ n ∈ range (∏ q ∈ S, q), (Y S D n) ^ 2
      = ∑ d ∈ D, ∑ d' ∈ D, ∏ q ∈ S, ((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card := by
  have key : ∀ d d' : ℕ, (∑ n ∈ range (∏ q ∈ S, q),
      (if ∀ q ∈ S, n % q ≠ d % q then 1 else 0) * (if ∀ q ∈ S, n % q ≠ d' % q then 1 else 0))
      = ∏ q ∈ S, ((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card := by
    intro d d'
    rw [← crt_card_prod S hS (fun q r => r ≠ d % q ∧ r ≠ d' % q), card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro n _
    rw [ite_zero_mul_ite_zero, mul_one]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩ q hq; exact ⟨h1 q hq, h2 q hq⟩
    · intro h; exact ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩
  calc ∑ n ∈ range (∏ q ∈ S, q), (Y S D n) ^ 2
      = ∑ n ∈ range (∏ q ∈ S, q), ∑ d ∈ D, ∑ d' ∈ D,
          (if ∀ q ∈ S, n % q ≠ d % q then 1 else 0) * (if ∀ q ∈ S, n % q ≠ d' % q then 1 else 0) := by
        apply sum_congr rfl
        intro n _
        rw [Y, card_eq_sum_ones, sum_filter, sq, sum_mul_sum]
    _ = ∑ d ∈ D, ∑ d' ∈ D, ∑ n ∈ range (∏ q ∈ S, q),
          (if ∀ q ∈ S, n % q ≠ d % q then 1 else 0) * (if ∀ q ∈ S, n % q ≠ d' % q then 1 else 0) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [sum_comm]
    _ = _ := by
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro d' _
        exact key d d'

/-- Per-prime count in the second moment: `q − 1` if `d ≡ d' (mod q)`, otherwise `q − 2`. -/
lemma card_filter_ne_ne {q : ℕ} (hq : 0 < q) (d d' : ℕ) :
    ((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card
      = if d % q = d' % q then q - 1 else q - 2 := by
  have hd : d % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
  have hd' : d' % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
  have hfil : (range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q) = ((range q).erase (d % q)).erase (d' % q) := by
    ext r; simp only [mem_filter, mem_erase]; tauto
  rw [hfil]
  split_ifs with h
  · rw [← h, erase_eq_of_notMem (by simp), card_erase_of_mem hd, card_range]
  · rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h, hd'⟩), card_erase_of_mem hd, card_range]; omega

/-- **L6 (Cauchy–Schwarz).** `(∑ Y)² ≤ #{n : Y n > 0} · ∑ Y²`. -/
lemma sq_sum_le_card_pos_mul (s : Finset ℕ) (Y : ℕ → ℕ) :
    (∑ n ∈ s, Y n) ^ 2 ≤ (s.filter (fun n => 0 < Y n)).card * ∑ n ∈ s, (Y n) ^ 2 := by
  have h1 : ∑ n ∈ s, Y n = ∑ n ∈ s.filter (fun n => 0 < Y n), Y n := by
    rw [sum_filter]; apply sum_congr rfl; intro n _; split_ifs with h <;> omega
  have h2 : ∑ n ∈ s.filter (fun n => 0 < Y n), (Y n) ^ 2 ≤ ∑ n ∈ s, (Y n) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [h1]
  calc (∑ n ∈ s.filter (fun n => 0 < Y n), Y n) ^ 2
      ≤ (s.filter (fun n => 0 < Y n)).card * ∑ n ∈ s.filter (fun n => 0 < Y n), (Y n) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ _ := Nat.mul_le_mul_left _ h2


/-- **L7a (off-diagonal factor).** If all `q ∈ S` satisfy `q ≥ z ≥ 2`, and at most `k` primes of `S`
have `d ≡ d' (mod q)`, then `∏ c_q(d,d') · ∏ q ≤ (∏ (q − 1))² · (z/(z−1))^k`. -/
lemma offdiag_bound (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) {z : ℕ} (hz : 2 ≤ z)
    (hzS : ∀ q ∈ S, z ≤ q) (d d' k : ℕ) (hk : (S.filter fun q => d % q = d' % q).card ≤ k) :
    (∏ q ∈ S, (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ)) * ∏ q ∈ S, (q : ℝ)
      ≤ (∏ q ∈ S, ((q : ℝ) - 1)) ^ 2 * ((z : ℝ) / (z - 1)) ^ k := by
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  set g : ℕ → ℝ := fun q => if d % q = d' % q then (q : ℝ) / (q - 1) else 1 with hg
  have hpt : ∀ q ∈ S, (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ) * q
      ≤ (((q : ℝ) - 1) * ((q : ℝ) - 1)) * g q := by
    intro q hq
    have hq2 : 2 ≤ q := (hS q hq).two_le
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    rw [card_filter_ne_ne (by omega)]
    simp only [hg]
    split_ifs with h
    · rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring_nf
      exact le_refl _
    · rw [Nat.cast_sub (by omega)]
      push_cast
      nlinarith
  have hg_nonneg : ∀ q ∈ S, 0 ≤ (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ) * q :=
    fun q _ => by positivity
  have hgprod : ∏ q ∈ S, g q ≤ ((z : ℝ) / (z - 1)) ^ k := by
    have hbase : (1 : ℝ) ≤ (z : ℝ) / (z - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    calc ∏ q ∈ S, g q = ∏ q ∈ S.filter (fun q => d % q = d' % q), (q : ℝ) / (q - 1) := by
          simp only [hg]
          rw [prod_ite, prod_const_one, mul_one]
      _ ≤ ∏ q ∈ S.filter (fun q => d % q = d' % q), (z : ℝ) / (z - 1) := by
          apply Finset.prod_le_prod
          · intro q hq
            have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hS q (mem_filter.1 hq).1).two_le
            exact div_nonneg (by linarith) (by linarith)
          · intro q hq
            have hzq : (z : ℝ) ≤ q := by exact_mod_cast hzS q (mem_filter.1 hq).1
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            nlinarith
      _ = ((z : ℝ) / (z - 1)) ^ (S.filter (fun q => d % q = d' % q)).card := prod_const _
      _ ≤ ((z : ℝ) / (z - 1)) ^ k := pow_le_pow_right₀ hbase hk
  have hg0 : ∀ q ∈ S, 0 ≤ g q := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
    simp only [hg]; split_ifs
    · exact div_nonneg (by linarith) (by linarith)
    · norm_num
  rw [← prod_mul_distrib, sq, ← prod_mul_distrib]
  calc ∏ q ∈ S, ((((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ) * q)
      ≤ ∏ q ∈ S, ((((q : ℝ) - 1) * ((q : ℝ) - 1)) * g q) := Finset.prod_le_prod hg_nonneg hpt
    _ = (∏ q ∈ S, (((q : ℝ) - 1) * ((q : ℝ) - 1))) * ∏ q ∈ S, g q := prod_mul_distrib
    _ ≤ (∏ q ∈ S, (((q : ℝ) - 1) * ((q : ℝ) - 1))) * ((z : ℝ) / (z - 1)) ^ k := by
        apply mul_le_mul_of_nonneg_left hgprod
        apply prod_nonneg
        intro q hq
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
        nlinarith

/-- Diagonal factor: `∏ c_q(d,d) = ∏ (q − 1)`. -/
lemma diag_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (d : ℕ) :
    (∏ q ∈ S, (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d % q)).card : ℝ))
      = ∏ q ∈ S, ((q : ℝ) - 1) := by
  apply prod_congr rfl
  intro q hq
  have hq2 := (hS q hq).two_le
  rw [card_filter_ne_ne (by omega), if_pos rfl, Nat.cast_sub (by omega)]
  simp

/-- **L7b (key inequality).** With `P = ∏ q`, `M = ∏ (q − 1)` and an off-diagonal bound with ratio `ρ ≥ 1`,
`#{n < P : Y(n) = 0} ≤ P · (P/(|D|·M) + ρ − 1)`. -/
lemma card_Y_zero_le (S D : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (hD : D.Nonempty) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hoff : ∀ d ∈ D, ∀ d' ∈ D, d ≠ d' →
      (∏ q ∈ S, (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ)) * ∏ q ∈ S, (q : ℝ)
        ≤ (∏ q ∈ S, ((q : ℝ) - 1)) ^ 2 * ρ) :
    (((range (∏ q ∈ S, q)).filter (fun n => Y S D n = 0)).card : ℝ)
      ≤ (∏ q ∈ S, (q : ℝ)) * ((∏ q ∈ S, (q : ℝ)) / (D.card * ∏ q ∈ S, ((q : ℝ) - 1)) + ρ - 1) := by
  set P : ℝ := ∏ q ∈ S, (q : ℝ) with hP
  set M : ℝ := ∏ q ∈ S, ((q : ℝ) - 1) with hM
  set c : ℝ := (D.card : ℝ) with hc
  have hPpos : 0 < P := prod_pos fun q hq => by exact_mod_cast (hS q hq).pos
  have hMpos : 0 < M := prod_pos fun q hq => by
    have : (2 : ℝ) ≤ q := by exact_mod_cast (hS q hq).two_le
    linarith
  have hcpos : 0 < c := by rw [hc]; exact_mod_cast hD.card_pos
  -- moments
  have hM1 : ((∑ n ∈ range (∏ q ∈ S, q), Y S D n : ℕ) : ℝ) = c * M := by
    rw [sum_Y S D hS, Nat.cast_mul, Nat.cast_prod, hM, hc]
    congr 1
    apply prod_congr rfl
    intro q hq
    rw [Nat.cast_sub (hS q hq).one_le]; simp
  have hM2 : ((∑ n ∈ range (∏ q ∈ S, q), (Y S D n) ^ 2 : ℕ) : ℝ) ≤ c * M + c ^ 2 * (M ^ 2 * ρ / P) := by
    rw [sum_Y_sq S D hS]
    push_cast
    have hterm : ∀ d ∈ D, ∀ d' ∈ D,
        (∏ q ∈ S, (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ))
          ≤ (if d = d' then M else 0) + M ^ 2 * ρ / P := by
      intro d hd d' hd'
      have hC : 0 ≤ M ^ 2 * ρ / P := by positivity
      by_cases h : d = d'
      · subst h; rw [if_pos rfl, diag_prod S hS d]; linarith
      · rw [if_neg h, zero_add, le_div_iff₀ hPpos]; exact hoff d hd d' hd' h
    calc ∑ d ∈ D, ∑ d' ∈ D, (∏ q ∈ S, (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ))
        ≤ ∑ d ∈ D, ∑ d' ∈ D, ((if d = d' then M else 0) + M ^ 2 * ρ / P) :=
          sum_le_sum fun d hd => sum_le_sum fun d' hd' => hterm d hd d' hd'
      _ = c * M + c ^ 2 * (M ^ 2 * ρ / P) := by
          simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
          rw [sum_ite_mem, inter_self, sum_const, nsmul_eq_mul, hc]; ring
  -- Cauchy–Schwarz
  have hCS := sq_sum_le_card_pos_mul (range (∏ q ∈ S, q)) (Y S D)
  have hCSR : (c * M) ^ 2 ≤ (((range (∏ q ∈ S, q)).filter (fun n => 0 < Y S D n)).card : ℝ)
      * (c * M + c ^ 2 * (M ^ 2 * ρ / P)) := by
    rw [← hM1]
    calc (((∑ n ∈ range (∏ q ∈ S, q), Y S D n : ℕ)) : ℝ) ^ 2
        ≤ (((range (∏ q ∈ S, q)).filter (fun n => 0 < Y S D n)).card : ℝ)
            * ((∑ n ∈ range (∏ q ∈ S, q), (Y S D n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hCS
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hM1]; exact hM2
  -- split range into zero / positive
  have hsplit : (((range (∏ q ∈ S, q)).filter (fun n => Y S D n = 0)).card : ℝ)
      + (((range (∏ q ∈ S, q)).filter (fun n => 0 < Y S D n)).card : ℝ) = P := by
    have h := card_filter_add_card_filter_not (s := range (∏ q ∈ S, q)) (fun n => Y S D n = 0)
    have h' : ((range (∏ q ∈ S, q)).filter (fun n => ¬ Y S D n = 0))
        = (range (∏ q ∈ S, q)).filter (fun n => 0 < Y S D n) := by
      apply filter_congr; intro n _; omega
    rw [h', card_range] at h
    rw [hP, ← Nat.cast_prod]; exact_mod_cast h
  -- algebra
  set Z := (((range (∏ q ∈ S, q)).filter (fun n => Y S D n = 0)).card : ℝ)
  set Pos := (((range (∏ q ∈ S, q)).filter (fun n => 0 < Y S D n)).card : ℝ)
  have hA : 0 < c * M := mul_pos hcpos hMpos
  set x : ℝ := P / (c * M) + ρ with hx
  have hxpos : 0 < x := by positivity
  have hB : c * M + c ^ 2 * (M ^ 2 * ρ / P) = (c * M) * x * (c * M) / P := by
    rw [hx]; field_simp
  have hPos : P / x ≤ Pos := by
    rw [hB] at hCSR
    rw [div_le_iff₀ hxpos]
    have : (c * M) ^ 2 * P ≤ Pos * ((c * M) * x * (c * M)) := by
      have h := mul_le_mul_of_nonneg_right hCSR hPpos.le
      calc (c * M) ^ 2 * P ≤ Pos * ((c * M) * x * (c * M) / P) * P := h
        _ = Pos * ((c * M) * x * (c * M)) := by field_simp
    have h2 : P * (c * M) ^ 2 ≤ (Pos * x) * (c * M) ^ 2 := by
      calc P * (c * M) ^ 2 = (c * M) ^ 2 * P := by ring
        _ ≤ Pos * ((c * M) * x * (c * M)) := this
        _ = (Pos * x) * (c * M) ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hfin : P - P / x ≤ P * (x - 1) := by
    have : 1 - 1 / x ≤ x - 1 := by
      rw [sub_le_iff_le_add]
      have : 0 ≤ (x - 1) ^ 2 / x := by positivity
      have e : (x - 1) ^ 2 / x = x - 2 + 1 / x := by field_simp; ring
      linarith
    calc P - P / x = P * (1 - 1 / x) := by ring
      _ ≤ P * (x - 1) := mul_le_mul_of_nonneg_left this hPpos.le
  have : Z ≤ P * (x - 1) := by linarith
  rw [hx] at this
  calc Z ≤ P * (P / (c * M) + ρ - 1) := this
    _ = _ := by rw [hP, hM, hc]

/-- **L7c.** If `d < d'`, `d' − d < z^(k+1)` and every `q ∈ S` is a prime `≥ z`, then at most `k` primes
of `S` satisfy `d ≡ d' (mod q)`: their product divides `d' − d`. -/
lemma card_common_le (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) {z k d d' : ℕ}
    (hzS : ∀ q ∈ S, z ≤ q) (hdd : d < d') (hΔ : d' - d < z ^ (k + 1)) :
    (S.filter fun q => d % q = d' % q).card ≤ k := by
  set T := S.filter fun q => d % q = d' % q with hT
  have hdvd : ∏ q ∈ T, q ∣ d' - d :=
    Finset.prod_primes_dvd _ (fun q hq => (hS q (mem_filter.1 hq).1).prime)
      (fun q hq => (Nat.modEq_iff_dvd' hdd.le).1 (mem_filter.1 hq).2)
  have hle : ∏ q ∈ T, q ≤ d' - d := Nat.le_of_dvd (by omega) hdvd
  have hpow : z ^ T.card ≤ ∏ q ∈ T, q := Finset.pow_card_le_prod _ _ _ (fun q hq => hzS q (mem_filter.1 hq).1)
  by_contra h
  push_neg at h
  have hz1 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · subst h0; simp at hΔ
    · exact h0
  have : z ^ (k + 1) ≤ z ^ T.card := Nat.pow_le_pow_right hz1 h
  omega

/-- **L8a (CRT counting, relation form).** For coprime nonzero `a, b`:
`#{n < a*b : R (n % a) (n % b)} = ∑_{r < a} #{s < b : R r s}`. -/
lemma crt_card_rel {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (co : a.Coprime b)
    (R : ℕ → ℕ → Prop) [∀ r, DecidablePred (R r)] :
    ((range (a * b)).filter (fun n => R (n % a) (n % b))).card
      = ∑ r ∈ range a, ((range b).filter (R r)).card := by
  have hprod : ((range a ×ˢ range b).filter (fun x => R x.1 x.2)).card
      = ∑ r ∈ range a, ((range b).filter (R r)).card := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    apply sum_congr rfl; intro r _
    rw [card_eq_sum_ones, sum_filter]
  rw [← hprod]
  apply card_nbij' (fun n => (n % a, n % b)) (fun x => (Nat.chineseRemainder co x.1 x.2 : ℕ))
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hn ⊢
    exact ⟨⟨Nat.mod_lt _ (Nat.pos_of_ne_zero ha), Nat.mod_lt _ (Nat.pos_of_ne_zero hb)⟩, hn.2⟩
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
    have h1 : (Nat.chineseRemainder co x.1 x.2 : ℕ) % a = x.1 := by
      rw [(Nat.chineseRemainder co x.1 x.2).prop.1, Nat.mod_eq_of_lt hx.1.1]
    have h2 : (Nat.chineseRemainder co x.1 x.2 : ℕ) % b = x.2 := by
      rw [(Nat.chineseRemainder co x.1 x.2).prop.2, Nat.mod_eq_of_lt hx.1.2]
    refine ⟨Nat.chineseRemainder_lt_mul co _ _ ha hb, ?_⟩
    rw [h1, h2]; exact hx.2
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    have hu := Nat.chineseRemainder_modEq_unique co (z := n) (Nat.mod_modEq n a).symm (Nat.mod_modEq n b).symm
    have hlt := Nat.chineseRemainder_lt_mul co (n % a) (n % b) ha hb
    unfold Nat.ModEq at hu
    rw [Nat.mod_eq_of_lt hn.1, Nat.mod_eq_of_lt hlt] at hu
    exact hu.symm
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
    ext
    · show (Nat.chineseRemainder co x.1 x.2 : ℕ) % a = x.1
      rw [(Nat.chineseRemainder co x.1 x.2).prop.1, Nat.mod_eq_of_lt hx.1.1]
    · show (Nat.chineseRemainder co x.1 x.2 : ℕ) % b = x.2
      rw [(Nat.chineseRemainder co x.1 x.2).prop.2, Nat.mod_eq_of_lt hx.1.2]

/-- **L8b (periodic counting).** Counting `n < T*m` by `n % T` gives exactly `m` copies of one period. -/
lemma card_filter_mod_range_mul (T m : ℕ) (_hT : 0 < T) (B : ℕ → Prop) [DecidablePred B] :
    ((range (T * m)).filter (fun n => B (n % T))).card = m * ((range T).filter B).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, range_add, filter_union, card_union_of_disjoint, ih, filter_map, card_map]
    · rw [Nat.succ_mul]
      congr 1
      congr 1
      apply filter_congr
      intro r hr
      simp only [Function.comp, addLeftEmbedding_apply]
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (mem_range.1 hr)]
    · exact disjoint_filter_filter (disjoint_range_addLeftEmbedding _ _)

/-- **L8c.** For any `x`, `#{n < x : B (n % T)} ≤ (x / T + 1) · #{r < T : B r}`. -/
lemma card_filter_mod_le (T x : ℕ) (hT : 0 < T) (B : ℕ → Prop) [DecidablePred B] :
    ((range x).filter (fun n => B (n % T))).card ≤ (x / T + 1) * ((range T).filter B).card := by
  rw [← card_filter_mod_range_mul T (x / T + 1) hT B]
  apply card_le_card
  apply filter_subset_filter
  intro n hn
  have h := Nat.lt_div_mul_add hT (a := x)
  have e : T * (x / T + 1) = x / T * T + T := by ring
  rw [mem_range] at hn ⊢
  rw [e]; omega

/-- `e^{−2t} ≤ 1 − t` for `0 ≤ t ≤ 1/2`. -/
lemma exp_neg_two_mul_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-2 * t) ≤ 1 - t := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.add_one_le_exp (t / (1 - t))
  have e1 : t / (1 - t) + 1 = 1 / (1 - t) := by field_simp; ring
  have h2 : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h3 : 1 / (1 - t) ≤ Real.exp (2 * t) := by
    rw [← e1]; exact h.trans (Real.exp_le_exp.mpr h2)
  have h4 : 1 ≤ (1 - t) * Real.exp (2 * t) := by
    rw [div_le_iff₀ hpos] at h3; linarith
  have h5 : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-2 * t), Real.exp_pos (2 * t)]

/-- **L9a (product lower bound).** `∏_{2^a < q ≤ 2^b} (1 − 1/q) ≥ exp(−8 · ∑_{a ≤ j < b} 1/j)`. -/
lemma prod_one_sub_inv_ge {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Real.exp (-8 * ∑ j ∈ Ico a b, (1 : ℝ) / j) ≤ ∏ q ∈ primesBetween a b, (1 - (1 : ℝ) / q) := by
  have hprime : ∀ q ∈ primesBetween a b, q.Prime := fun q hq =>
    (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2
  have hsum := sum_inv_primesBetween_le ha b
  have hsum' : ∑ j ∈ Ico a b, (4 : ℝ) / j = 4 * ∑ j ∈ Ico a b, (1 : ℝ) / j := by
    rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  calc Real.exp (-8 * ∑ j ∈ Ico a b, (1 : ℝ) / j)
      ≤ Real.exp (∑ q ∈ primesBetween a b, (-2 * ((1 : ℝ) / q))) := by
        apply Real.exp_le_exp.mpr
        rw [← mul_sum]
        linarith
    _ = ∏ q ∈ primesBetween a b, Real.exp (-2 * ((1 : ℝ) / q)) := Real.exp_sum _ _
    _ ≤ ∏ q ∈ primesBetween a b, (1 - (1 : ℝ) / q) := by
        apply Finset.prod_le_prod (fun q _ => (Real.exp_pos _).le)
        intro q hq
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hprime q hq).two_le
        apply exp_neg_two_mul_le_one_sub (by positivity)
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Crude harmonic bound: `∑_{a ≤ j < b} 1/j ≤ b / a` for `a ≥ 1`. -/
lemma sum_Ico_inv_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) : ∑ j ∈ Ico a b, (1 : ℝ) / j ≤ (b : ℝ) / a := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  calc ∑ j ∈ Ico a b, (1 : ℝ) / j ≤ ∑ j ∈ Ico a b, (1 : ℝ) / a := by
        apply sum_le_sum; intro j hj
        have : (a : ℝ) ≤ j := by exact_mod_cast (mem_Ico.1 hj).1
        exact one_div_le_one_div_of_le (by linarith) this
    _ = ((b - a : ℕ) : ℝ) / a := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    _ ≤ (b : ℝ) / a := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact_mod_cast Nat.sub_le b a

/-- **L9b (local step).** If `n − d ≥ 2` has no prime factor `≤ B`, is not prime, and `d + K ≤ B + 1`,
then `n + K ≤ F n`. -/
lemma witness_of_rough {n d K B : ℕ} (hd1 : 1 ≤ d) (hdn : d + 2 ≤ n) (hK : d + K ≤ B + 1)
    (hrough : ∀ q, q.Prime → q ≤ B → ¬ q ∣ n - d) (hnp : ¬ (n - d).Prime) : n + K ≤ F n := by
  have hm1 : 1 < n - d := by omega
  have hc : (n - d).Composite := ⟨hm1, hnp⟩
  have hmf : B < (n - d).minFac := by
    by_contra h
    push Not at h
    exact hrough _ (Nat.minFac_prime (by omega)) h (Nat.minFac_dvd _)
  have e : n - (n - d) = d := by omega
  have h1 : n - (n - d) + K ≤ B + 1 := by rw [e]; exact hK
  exact le_F_of_witness (m := n - d) (by omega) hc (h1.trans (Nat.succ_le_of_lt hmf))

/-- **L9c (roughness from the two conditions).** If `(n − d) % (2^a)# = 1` and `n % q ≠ d % q` for every
prime `q ∈ (2^a, 2^b]`, then `n − d` has no prime factor `≤ 2^b`. -/
lemma rough_of_conditions {n d a b : ℕ} (hdn : d ≤ n) (hQ : (n - d) % primorial (2 ^ a) = 1)
    (hS : ∀ q ∈ primesBetween a b, n % q ≠ d % q) :
    ∀ q, q.Prime → q ≤ 2 ^ b → ¬ q ∣ n - d := by
  intro q hq hqb hdvd
  by_cases h : q ≤ 2 ^ a
  · have hqQ : q ∣ primorial (2 ^ a) := (hq.dvd_primorial_iff).2 h
    have : q ∣ (n - d) % primorial (2 ^ a) := (Nat.dvd_mod_iff hqQ).2 hdvd
    rw [hQ] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  · have hmem : q ∈ primesBetween a b := by
      simp only [primesBetween, mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hqb, hq⟩, by omega⟩
    exact hS q hmem ((Nat.modEq_iff_dvd' hdn).2 hdvd).symm

end Erdos385.TheoremB
