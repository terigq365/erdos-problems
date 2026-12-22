import FormalConjecturesForMathlib
import FormalConjectures.ErdosProblems.«385»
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

/-! ## Parameters, all driven by one integer `a ≥ 1`. -/

/-- Small-prime modulus `Q = (2^a)#`. -/
def Qa (a : ℕ) : ℕ := primorial (2 ^ a)
/-- Large primes run over `(2^a, 2^{3·2^a}]`. -/
def bb (a : ℕ) : ℕ := 3 * 2 ^ a
/-- Number of shifts per residue class. -/
def La (a : ℕ) : ℕ := 2 ^ (2 ^ a - 2)
/-- Shift range bound `y = 2^{b−1}`. -/
def yy (a : ℕ) : ℕ := 2 ^ (bb a - 1)
/-- The shifts for `n ≡ r (mod Q)`: `d = ((r + Q − 1) % Q) + Q·(j+1)`, `j < L`. Each satisfies `n − d ≡ 1 (mod Q)`. -/
def Dset (a r : ℕ) : Finset ℕ :=
  (range (La a)).image (fun j => (r + Qa a - 1) % Qa a + Qa a * (j + 1))

lemma Qa_pos (a : ℕ) : 0 < Qa a := primorial_pos _

lemma two_le_Qa {a : ℕ} (ha : 1 ≤ a) : 2 ≤ Qa a := by
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have : 2 ∣ Qa a := (Nat.prime_two.dvd_primorial_iff).2 h2
  exact Nat.le_of_dvd (Qa_pos a) this

lemma card_Dset (a r : ℕ) : (Dset a r).card = La a := by
  rw [Dset, card_image_of_injective _ (fun i j h => by
    have hQ := Qa_pos a
    have : Qa a * (i + 1) = Qa a * (j + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hQ this
    omega), card_range]

lemma Q_mul_L_succ_le {a : ℕ} (ha : 1 ≤ a) : Qa a * (La a + 1) ≤ yy a := by
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hQ : Qa a ≤ 2 ^ (2 * 2 ^ a) := by
    calc Qa a ≤ 4 ^ (2 ^ a) := primorial_le_four_pow _
      _ = 2 ^ (2 * 2 ^ a) := by rw [pow_mul]; norm_num
  have hL : La a + 1 ≤ 2 ^ (2 ^ a - 1) := by
    have : La a + 1 ≤ 2 * La a := by
      have : 1 ≤ La a := Nat.one_le_two_pow
      omega
    calc La a + 1 ≤ 2 * La a := this
      _ = 2 ^ (2 ^ a - 1) := by
          rw [La, ← pow_succ']; congr 1; omega
  calc Qa a * (La a + 1) ≤ 2 ^ (2 * 2 ^ a) * 2 ^ (2 ^ a - 1) := Nat.mul_le_mul hQ hL
    _ = yy a := by rw [← pow_add, yy, bb]; congr 1; omega

lemma mem_Dset {a r d : ℕ} (ha : 1 ≤ a) (hd : d ∈ Dset a r) :
    1 ≤ d ∧ d ≤ yy a ∧ d % Qa a = (r + Qa a - 1) % Qa a := by
  simp only [Dset, mem_image, mem_range] at hd
  obtain ⟨j, hj, rfl⟩ := hd
  have hQ := Qa_pos a
  have hc : (r + Qa a - 1) % Qa a < Qa a := Nat.mod_lt _ hQ
  refine ⟨?_, ?_, ?_⟩
  · have : Qa a * (j + 1) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · have h1 := Q_mul_L_succ_le ha
    have h2 : Qa a * (j + 1) ≤ Qa a * La a := Nat.mul_le_mul_left _ (by omega)
    have h3 : Qa a * (La a + 1) = Qa a * La a + Qa a := by ring
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- For `n % Q = r` and `d ∈ Dset a r` with `d ≤ n`: `(n − d) % Q = 1`. -/
lemma sub_mod_Q_eq_one {a n d : ℕ} (ha : 1 ≤ a) (hd : d ∈ Dset a (n % Qa a)) (hdn : d ≤ n) :
    (n - d) % Qa a = 1 := by
  have hQ2 := two_le_Qa ha
  have hdm := (mem_Dset ha hd).2.2
  -- d + 1 ≡ n (mod Q)
  have h1 : d + 1 ≡ n [MOD Qa a] := by
    have hA : d ≡ n % Qa a + Qa a - 1 [MOD Qa a] := hdm
    have hB : d + 1 ≡ n % Qa a + Qa a - 1 + 1 [MOD Qa a] := hA.add_right 1
    have hC : n % Qa a + Qa a - 1 + 1 = n % Qa a + Qa a := by omega
    rw [hC] at hB
    have hD : n % Qa a + Qa a ≡ n % Qa a [MOD Qa a] := by
      show (n % Qa a + Qa a) % Qa a = (n % Qa a) % Qa a
      rw [Nat.add_mod_right]
    exact hB.trans (hD.trans (Nat.mod_modEq n _))
  have h2 : (n - d) + d ≡ 1 + d [MOD Qa a] := by
    rw [Nat.sub_add_cancel hdn, add_comm 1 d]; exact h1.symm
  have h3 : n - d ≡ 1 [MOD Qa a] := Nat.ModEq.add_right_cancel' d h2
  rw [h3, Nat.mod_eq_of_lt (by omega)]

/-- Large primes for parameter `a`. -/
def Sa (a : ℕ) : Finset ℕ := primesBetween a (bb a)

lemma Sa_prime {a q : ℕ} (hq : q ∈ Sa a) : q.Prime := (Nat.mem_primesLE.1 (mem_filter.1 hq).1).2
lemma Sa_gt {a q : ℕ} (hq : q ∈ Sa a) : 2 ^ a < q := (mem_filter.1 hq).2

/-- The ratio `ρ(a) = (z/(z−1))^k` with `z = 2^a`, `k = (b−1)/a`. -/
noncomputable def rho (a : ℕ) : ℝ := (((2 ^ a : ℕ) : ℝ) / ((2 ^ a : ℕ) - 1)) ^ ((bb a - 1) / a)

lemma one_le_rho {a : ℕ} (ha : 1 ≤ a) : 1 ≤ rho a := by
  have h2 : (2 : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    exact_mod_cast this
  apply one_le_pow₀
  rw [le_div_iff₀ (by linarith)]; linarith

/-- **L10 (per-class bound).** For every residue class `c`, the number of `s < P_S` with no surviving shift is
at most `P_S · (P_S/(L·M) + ρ − 1)`. -/
lemma class_bound {a : ℕ} (ha : 1 ≤ a) (c : ℕ) :
    (((range (∏ q ∈ Sa a, q)).filter (fun s => Y (Sa a) (Dset a c) s = 0)).card : ℝ)
      ≤ (∏ q ∈ Sa a, (q : ℝ)) * ((∏ q ∈ Sa a, (q : ℝ)) / ((La a : ℝ) * ∏ q ∈ Sa a, ((q : ℝ) - 1))
          + rho a - 1) := by
  have hS : ∀ q ∈ Sa a, q.Prime := fun q hq => Sa_prime hq
  have hD : (Dset a c).Nonempty := by
    rw [← card_pos, card_Dset]; exact Nat.one_le_two_pow
  have h2a : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hzS : ∀ q ∈ Sa a, 2 ^ a ≤ q := fun q hq => (Sa_gt hq).le
  -- the exponent bound: d' − d < (2^a)^(k+1)
  have hpow : yy a ≤ (2 ^ a) ^ ((bb a - 1) / a + 1) := by
    rw [yy, ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have := Nat.lt_mul_div_succ (bb a - 1) (show 0 < a by omega)
    omega
  have hk : ∀ d ∈ Dset a c, ∀ d' ∈ Dset a c, d ≠ d' →
      ((Sa a).filter fun q => d % q = d' % q).card ≤ (bb a - 1) / a := by
    intro d hd d' hd' hne
    have hd1 := mem_Dset ha hd
    have hd1' := mem_Dset ha hd'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact card_common_le (Sa a) hS (k := (bb a - 1) / a) hzS h (by omega)
    · have := card_common_le (Sa a) hS (k := (bb a - 1) / a) hzS h (by omega)
      have e : ((Sa a).filter fun q => d % q = d' % q) = ((Sa a).filter fun q => d' % q = d % q) :=
        filter_congr fun q _ => eq_comm
      rw [e]; exact this
  have hoff : ∀ d ∈ Dset a c, ∀ d' ∈ Dset a c, d ≠ d' →
      (∏ q ∈ Sa a, (((range q).filter (fun r => r ≠ d % q ∧ r ≠ d' % q)).card : ℝ)) * ∏ q ∈ Sa a, (q : ℝ)
        ≤ (∏ q ∈ Sa a, ((q : ℝ) - 1)) ^ 2 * rho a := by
    intro d hd d' hd' hne
    have := offdiag_bound (Sa a) hS h2a hzS d d' _ (hk d hd d' hd' hne)
    simpa [rho] using this
  have key := card_Y_zero_le (Sa a) (Dset a c) hS hD (one_le_rho ha) hoff
  rw [card_Dset] at key
  exact key

/-- `P_S = ∏_{q ∈ S} q` and the full period `T = Q · P_S`. -/
def PS (a : ℕ) : ℕ := ∏ q ∈ Sa a, q
def Tper (a : ℕ) : ℕ := Qa a * PS a

lemma PS_pos (a : ℕ) : 0 < PS a := prod_pos fun q hq => (Sa_prime hq).pos

lemma coprime_Q_PS (a : ℕ) : (Qa a).Coprime (PS a) := by
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.symm
  rw [(Sa_prime hq).coprime_iff_not_dvd, Qa, (Sa_prime hq).dvd_primorial_iff]
  have := Sa_gt hq; omega

lemma Y_mod (S D : Finset ℕ) (n : ℕ) {m : ℕ} (hm : ∀ q ∈ S, q ∣ m) : Y S D (n % m) = Y S D n := by
  unfold Y; congr 1
  apply filter_congr; intro _ _
  apply forall₂_congr; intro q hq
  rw [Nat.mod_mod_of_dvd n (hm q hq)]

/-- Bad residues mod `T`: no surviving shift. -/
def BadRes (a r : ℕ) : Prop := Y (Sa a) (Dset a (r % Qa a)) (r % PS a) = 0

instance (a : ℕ) : DecidablePred (BadRes a) := fun r => by unfold BadRes; infer_instance

/-- `β(a) = P_S/(L·M) + ρ − 1`. -/
noncomputable def beta (a : ℕ) : ℝ :=
  (∏ q ∈ Sa a, (q : ℝ)) / ((La a : ℝ) * ∏ q ∈ Sa a, ((q : ℝ) - 1)) + rho a - 1

/-- **L11 (bad residues).** `#{r < T : BadRes a r} ≤ T · β(a)`. -/
lemma card_badRes_le {a : ℕ} (ha : 1 ≤ a) :
    (((range (Tper a)).filter (BadRes a)).card : ℝ) ≤ (Tper a : ℝ) * beta a := by
  have hcount := crt_card_rel (Qa_pos a).ne' (PS_pos a).ne' (coprime_Q_PS a)
    (fun c s => Y (Sa a) (Dset a c) s = 0)
  have hfilt : (range (Tper a)).filter (BadRes a)
      = (range (Qa a * PS a)).filter (fun n => Y (Sa a) (Dset a (n % Qa a)) (n % PS a) = 0) := rfl
  rw [hfilt, hcount]
  push_cast
  calc ∑ c ∈ range (Qa a), (((range (PS a)).filter (fun s => Y (Sa a) (Dset a c) s = 0)).card : ℝ)
      ≤ ∑ c ∈ range (Qa a), (PS a : ℝ) * beta a := by
        apply sum_le_sum; intro c _
        have := class_bound ha c
        rw [PS, Nat.cast_prod]; unfold beta; exact this
    _ = (Tper a : ℝ) * beta a := by
        rw [sum_const, card_range, nsmul_eq_mul, Tper]; push_cast; ring

/-- **L12 (main inclusion).** For `K ≤ yy a`, every `n < x` with `F n < n + K` is a bad residue mod `T`,
or `n − d` is prime for some `1 ≤ d ≤ y`, or `n < y + 2`. -/
lemma bad_subset {a K : ℕ} (ha : 1 ≤ a) (hK : K ≤ yy a) (x : ℕ) :
    (range x).filter (fun n => F n < n + K)
      ⊆ ((range x).filter (fun n => BadRes a (n % Tper a))
        ∪ (range x).filter (fun n => ∃ d ∈ Icc 1 (yy a), d < n ∧ (n - d).Prime))
        ∪ range (yy a + 2) := by
  intro n hn
  rw [mem_filter] at hn
  rw [mem_union, mem_union, mem_filter, mem_filter, mem_range]
  by_cases hsmall : n < yy a + 2
  · right; exact mem_range.2 hsmall
  left
  have hnx : n < x := mem_range.1 hn.1
  have hdvdT : ∀ q ∈ Sa a, q ∣ Tper a := fun q hq =>
    Dvd.dvd.mul_left (dvd_prod_of_mem _ hq) _
  have hPST : PS a ∣ Tper a := Dvd.intro_left _ rfl
  have hQT : Qa a ∣ Tper a := Dvd.intro _ rfl
  by_cases hbad : Y (Sa a) (Dset a (n % Qa a)) n = 0
  · left
    refine ⟨hnx, ?_⟩
    unfold BadRes
    rw [Nat.mod_mod_of_dvd n hQT, Nat.mod_mod_of_dvd n hPST]
    rw [Y_mod (m := PS a) (Sa a) _ n (by intro q hq; unfold PS; exact dvd_prod_of_mem _ hq)]
    exact hbad
  · right
    refine ⟨hnx, ?_⟩
    have hpos : 0 < Y (Sa a) (Dset a (n % Qa a)) n := Nat.pos_of_ne_zero hbad
    unfold Y at hpos
    obtain ⟨d, hd⟩ := card_pos.1 hpos
    rw [mem_filter] at hd
    obtain ⟨hdD, hdS⟩ := hd
    have hprops := mem_Dset ha hdD
    have hdy : d ≤ yy a := hprops.2.1
    have hdn : d + 2 ≤ n := by omega
    refine ⟨d, mem_Icc.2 ⟨hprops.1, hdy⟩, by omega, ?_⟩
    by_contra hnp
    have hmod := sub_mod_Q_eq_one ha hdD (by omega)
    have hrough := rough_of_conditions (b := bb a) (by omega) hmod hdS
    have hKB : d + K ≤ 2 ^ bb a + 1 := by
      have hb1 : 1 ≤ bb a := by unfold bb; have := Nat.one_le_two_pow (n := a); omega
      have : 2 * yy a = 2 ^ bb a := by
        rw [yy, ← pow_succ']; congr 1; omega
      omega
    have := witness_of_rough hprops.1 hdn hKB hrough hnp
    have := hn.2
    omega

/-- Shifted primes: `#{n < x : ∃ d ∈ [1, y], d < n ∧ n − d prime} ≤ y · π(x)`. -/
lemma card_shift_primes_le (y x : ℕ) :
    ((range x).filter (fun n => ∃ d ∈ Icc 1 y, d < n ∧ (n - d).Prime)).card ≤ y * Nat.primeCounting x := by
  have hsub : (range x).filter (fun n => ∃ d ∈ Icc 1 y, d < n ∧ (n - d).Prime)
      ⊆ (Icc 1 y).biUnion (fun d => (range x).filter (fun n => d < n ∧ (n - d).Prime)) := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨d, hd, hdn, hp⟩ := hn.2
    exact mem_biUnion.2 ⟨d, hd, mem_filter.2 ⟨hn.1, hdn, hp⟩⟩
  have heach : ∀ d ∈ Icc 1 y, ((range x).filter (fun n => d < n ∧ (n - d).Prime)).card ≤ Nat.primeCounting x := by
    intro d _
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card_of_injOn (fun n => n - d)
    · intro n hn
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
      rw [mem_coe, Nat.mem_primesLE]
      refine ⟨?_, hn.2.2⟩
      show n - d ≤ x
      omega
    · intro n hn m hm h
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn hm
      simp only at h
      omega
  calc _ ≤ ((Icc 1 y).biUnion (fun d => (range x).filter (fun n => d < n ∧ (n - d).Prime))).card :=
        card_le_card hsub
    _ ≤ ∑ d ∈ Icc 1 y, ((range x).filter (fun n => d < n ∧ (n - d).Prime)).card := card_biUnion_le
    _ ≤ ∑ d ∈ Icc 1 y, Nat.primeCounting x := sum_le_sum heach
    _ = y * Nat.primeCounting x := by rw [sum_const, Nat.card_Icc, smul_eq_mul]; congr 1

lemma beta_nonneg {a : ℕ} (ha : 1 ≤ a) : 0 ≤ beta a := by
  unfold beta
  have h1 := one_le_rho ha
  have h2 : 0 ≤ (∏ q ∈ Sa a, (q : ℝ)) / ((La a : ℝ) * ∏ q ∈ Sa a, ((q : ℝ) - 1)) := by
    apply div_nonneg (prod_nonneg fun q _ => by positivity)
    apply mul_nonneg (by positivity)
    apply prod_nonneg; intro q hq
    have : (2 : ℝ) ≤ q := by exact_mod_cast (Sa_prime hq).two_le
    linarith
  linarith

/-- **L13 (counting bound).** For `1 ≤ a`, `K ≤ y(a)`:
`#{n < x : F n < n + K} ≤ (x + T)·β(a) + y·π(x) + (y + 2)`. -/
lemma count_bound {a K : ℕ} (ha : 1 ≤ a) (hK : K ≤ yy a) (x : ℕ) :
    (((range x).filter (fun n => F n < n + K)).card : ℝ)
      ≤ ((x : ℝ) + Tper a) * beta a + (yy a : ℝ) * Nat.primeCounting x + ((yy a : ℝ) + 2) := by
  have hT : 0 < Tper a := Nat.mul_pos (Qa_pos a) (PS_pos a)
  have h1 := card_le_card (bad_subset ha hK x)
  have h2 := card_union_le (((range x).filter (fun n => BadRes a (n % Tper a))
        ∪ (range x).filter (fun n => ∃ d ∈ Icc 1 (yy a), d < n ∧ (n - d).Prime))) (range (yy a + 2))
  have h3 := card_union_le ((range x).filter (fun n => BadRes a (n % Tper a)))
        ((range x).filter (fun n => ∃ d ∈ Icc 1 (yy a), d < n ∧ (n - d).Prime))
  have hA := card_filter_mod_le (Tper a) x hT (BadRes a)
  have hB := card_shift_primes_le (yy a) x
  have hres := card_badRes_le ha
  have hbeta := beta_nonneg ha
  have hAR : (((range x).filter (fun n => BadRes a (n % Tper a))).card : ℝ) ≤ ((x : ℝ) + Tper a) * beta a := by
    have hxT : ((x / Tper a + 1 : ℕ) : ℝ) * (Tper a : ℝ) ≤ (x : ℝ) + Tper a := by
      have : (x / Tper a) * Tper a ≤ x := Nat.div_mul_le_self x _
      have : ((x / Tper a + 1) * Tper a : ℕ) ≤ x + Tper a := by rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast this
    calc (((range x).filter (fun n => BadRes a (n % Tper a))).card : ℝ)
        ≤ ((x / Tper a + 1 : ℕ) : ℝ) * (((range (Tper a)).filter (BadRes a)).card : ℝ) := by exact_mod_cast hA
      _ ≤ ((x / Tper a + 1 : ℕ) : ℝ) * ((Tper a : ℝ) * beta a) :=
          mul_le_mul_of_nonneg_left hres (by positivity)
      _ = (((x / Tper a + 1 : ℕ) : ℝ) * (Tper a : ℝ)) * beta a := by ring
      _ ≤ ((x : ℝ) + Tper a) * beta a := mul_le_mul_of_nonneg_right hxT hbeta
  have hBR : (((range x).filter (fun n => ∃ d ∈ Icc 1 (yy a), d < n ∧ (n - d).Prime)).card : ℝ)
      ≤ (yy a : ℝ) * Nat.primeCounting x := by exact_mod_cast hB
  have hCR : ((range (yy a + 2)).card : ℝ) = (yy a : ℝ) + 2 := by rw [card_range]; push_cast; ring
  have htot : (((range x).filter (fun n => F n < n + K)).card : ℝ)
      ≤ (((range x).filter (fun n => BadRes a (n % Tper a))).card : ℝ)
        + (((range x).filter (fun n => ∃ d ∈ Icc 1 (yy a), d < n ∧ (n - d).Prime)).card : ℝ)
        + ((range (yy a + 2)).card : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_right h3 _))
    exact_mod_cast this
  linarith

lemma rho_le {a : ℕ} (ha : 1 ≤ a) : rho a ≤ Real.exp (6 / a) := by
  set z : ℝ := ((2 ^ a : ℕ) : ℝ) with hz
  have h2 : (2 : ℝ) ≤ z := by
    have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    rw [hz]; exact_mod_cast this
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set k : ℕ := (bb a - 1) / a with hk
  have hbase : z / (z - 1) ≤ Real.exp (1 / (z - 1)) := by
    have hz1 : z - 1 ≠ 0 := by linarith
    have e : z / (z - 1) = 1 / (z - 1) + 1 := by field_simp; ring
    rw [e]; exact Real.add_one_le_exp _
  have hk_le : (k : ℝ) ≤ 3 * z / a := by
    have h1 : (k : ℝ) ≤ ((bb a - 1 : ℕ) : ℝ) / a := Nat.cast_div_le
    have h2' : ((bb a - 1 : ℕ) : ℝ) ≤ 3 * z := by
      have : bb a - 1 ≤ 3 * 2 ^ a := by unfold bb; omega
      rw [hz]; exact_mod_cast this
    calc (k : ℝ) ≤ ((bb a - 1 : ℕ) : ℝ) / a := h1
      _ ≤ 3 * z / a := div_le_div_of_nonneg_right h2' (by linarith)
  calc rho a = (z / (z - 1)) ^ k := rfl
    _ ≤ (Real.exp (1 / (z - 1))) ^ k := pow_le_pow_left₀ (by apply div_nonneg <;> linarith) hbase k
    _ = Real.exp (k * (1 / (z - 1))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (6 / a) := by
        apply Real.exp_le_exp.mpr
        have hz1 : 0 < z - 1 := by linarith
        rw [mul_one_div, div_le_div_iff₀ hz1 (by linarith)]
        have : (k : ℝ) * a ≤ 3 * z := by
          rw [le_div_iff₀ (by linarith)] at hk_le; linarith
        nlinarith

/-- **L14 (β bound).** `β(a) ≤ exp(8·b/a)/L + exp(6/a) − 1`. -/
lemma beta_le {a : ℕ} (ha : 1 ≤ a) :
    beta a ≤ Real.exp (8 * (bb a : ℝ) / a) / (La a : ℝ) + Real.exp (6 / a) - 1 := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set π0 : ℝ := ∏ q ∈ Sa a, (1 - (1 : ℝ) / q) with hπ0
  have hprod : Real.exp (-(8 * (bb a : ℝ) / a)) ≤ π0 := by
    have h1 := prod_one_sub_inv_ge ha (bb a)
    have h2 := sum_Ico_inv_le ha (bb a)
    calc Real.exp (-(8 * (bb a : ℝ) / a)) ≤ Real.exp (-8 * ∑ j ∈ Ico a (bb a), (1 : ℝ) / j) := by
          apply Real.exp_le_exp.mpr
          have : 8 * ∑ j ∈ Ico a (bb a), (1 : ℝ) / j ≤ 8 * ((bb a : ℝ) / a) := by linarith
          rw [mul_div_assoc]; linarith
      _ ≤ π0 := h1
  have hπpos : 0 < π0 := lt_of_lt_of_le (Real.exp_pos _) hprod
  have hM : ∏ q ∈ Sa a, ((q : ℝ) - 1) = (∏ q ∈ Sa a, (q : ℝ)) * π0 := by
    rw [hπ0, ← prod_mul_distrib]
    apply prod_congr rfl; intro q hq
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (Sa_prime hq).ne_zero
    field_simp
  have hPpos : 0 < ∏ q ∈ Sa a, (q : ℝ) := prod_pos fun q hq => by exact_mod_cast (Sa_prime hq).pos
  have hL : (0 : ℝ) < La a := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ La a)
  have hfirst : (∏ q ∈ Sa a, (q : ℝ)) / ((La a : ℝ) * ∏ q ∈ Sa a, ((q : ℝ) - 1))
      ≤ Real.exp (8 * (bb a : ℝ) / a) / (La a : ℝ) := by
    rw [hM]
    have e : (∏ q ∈ Sa a, (q : ℝ)) / ((La a : ℝ) * ((∏ q ∈ Sa a, (q : ℝ)) * π0)) = 1 / ((La a : ℝ) * π0) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hL]
    have : 1 ≤ Real.exp (8 * (bb a : ℝ) / a) * π0 := by
      have h := mul_le_mul_of_nonneg_left hprod (Real.exp_pos (8 * (bb a : ℝ) / a)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    nlinarith
  unfold beta
  linarith [rho_le ha]

lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2)]

/-- For `a ≥ 48`: `exp(8b/a)/L ≤ 4 r^a` with `r = e^{1/2}/2 < 1`. -/
lemma first_term_le {a : ℕ} (ha : 48 ≤ a) :
    Real.exp (8 * (bb a : ℝ) / a) / (La a : ℝ) ≤ 4 * (Real.exp (1 / 2) / 2) ^ a := by
  have haR : (48 : ℝ) ≤ a := by exact_mod_cast ha
  set N : ℕ := 2 ^ a with hN
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbb : (bb a : ℝ) = 3 * (N : ℝ) := by unfold bb; rw [hN]; push_cast; ring
  have hexp : Real.exp (8 * (bb a : ℝ) / a) ≤ Real.exp (1 / 2) ^ N := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [hbb, div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ N := by positivity
    nlinarith
  have hL : (La a : ℝ) = (2 : ℝ) ^ N / 4 := by
    have : (La a) * 4 = 2 ^ N := by
      rw [La, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have h' : ((La a : ℕ) : ℝ) * 4 = (2 : ℝ) ^ N := by exact_mod_cast this
    linarith
  have hr0 : 0 ≤ Real.exp (1 / 2) / 2 := by positivity
  have hr1 : Real.exp (1 / 2) / 2 ≤ 1 := by linarith [exp_half_lt_two]
  have haN : a ≤ N := (Nat.lt_two_pow_self).le
  calc Real.exp (8 * (bb a : ℝ) / a) / (La a : ℝ)
      ≤ Real.exp (1 / 2) ^ N / ((2 : ℝ) ^ N / 4) := by
        rw [hL]; exact div_le_div_of_nonneg_right hexp (by positivity)
    _ = 4 * (Real.exp (1 / 2) / 2) ^ N := by rw [div_pow]; field_simp
    _ ≤ 4 * (Real.exp (1 / 2) / 2) ^ a := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_of_le_one hr0 hr1 haN

/-- **L15.** `β(a)` can be made arbitrarily small with `a` arbitrarily large. -/
lemma beta_small (ε : ℝ) (hε : 0 < ε) (M : ℕ) : ∃ a, M ≤ a ∧ 1 ≤ a ∧ beta a < ε := by
  set r := Real.exp (1 / 2) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by have := exp_half_lt_two; simp only [r]; linarith
  have h1 : Tendsto (fun a : ℕ => 4 * r ^ a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul 4
  have h2 : Tendsto (fun a : ℕ => Real.exp (6 / a) - 1) atTop (𝓝 0) := by
    have h6 : Tendsto (fun a : ℕ => (6 : ℝ) / a) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 6
    have := ((Real.continuous_exp.tendsto 0).comp h6).sub_const 1
    simpa using this
  have hg := h1.add h2
  rw [add_zero] at hg
  have hev := (hg.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (max M 48))
  obtain ⟨a, hga, haM⟩ := hev.exists
  have ha48 : 48 ≤ a := le_trans (le_max_right _ _) haM
  refine ⟨a, le_trans (le_max_left _ _) haM, by omega, ?_⟩
  have hb := beta_le (show 1 ≤ a by omega)
  have hf := first_term_le ha48
  linarith

/-- **Theorem B (fixed-`K` form), fully formalized.** For every `K`, the set of `n` with `F n < n + K`
has natural density `0`. Equivalently, `F n − n → ∞` along a set of density one. -/
theorem density_zero (K : ℕ) :
    Tendsto (fun x : ℕ => ((((range x).filter (fun n => F n < n + K)).card : ℝ) / x)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro ε hε
    filter_upwards with x
    exact lt_of_lt_of_le hε (by positivity)
  · intro ε hε
    obtain ⟨a, haK, ha1, hβ⟩ := beta_small (ε / 2) (by linarith) K
    have hK : K ≤ yy a := by
      have h1 : a ≤ bb a - 1 := by
        unfold bb; have := (Nat.lt_two_pow_self (n := a)); omega
      have h2 : bb a - 1 < yy a := Nat.lt_two_pow_self
      omega
    set C : ℝ := (Tper a : ℝ) * beta a + (yy a : ℝ) + 2 with hC
    have hlim : Tendsto (fun x : ℕ => C / x + (yy a : ℝ) * ((Nat.primeCounting x : ℝ) / x)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat C).add (tendsto_primeCounting_div.const_mul (yy a : ℝ))
      simpa using this
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)), eventually_ge_atTop 1] with x hx hx1
    have hb := count_bound ha1 hK x
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
    have hβ0 := beta_nonneg ha1
    rw [div_lt_iff₀ hxpos]
    have e : C + (yy a : ℝ) * Nat.primeCounting x
        = x * (C / x + (yy a : ℝ) * ((Nat.primeCounting x : ℝ) / x)) := by
      field_simp
    have hlt : x * (C / x + (yy a : ℝ) * ((Nat.primeCounting x : ℝ) / x)) < x * (ε / 2) :=
      mul_lt_mul_of_pos_left hx hxpos
    have hβx : (x : ℝ) * beta a ≤ x * (ε / 2) := mul_le_mul_of_nonneg_left hβ.le hxpos.le
    nlinarith

#print axioms density_zero

example : Erdos385.TheoremB.F = _root_.Erdos385.F := rfl

theorem density_zero_official (K : ℕ) :
    Tendsto (fun x : ℕ => ((((range x).filter (fun n => _root_.Erdos385.F n < n + K)).card : ℝ) / x)) atTop (𝓝 0) :=
  density_zero K
#print axioms density_zero_official

end Erdos385.TheoremB
