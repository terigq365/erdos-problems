import Mathlib

open Finset

namespace Erdos385.TheoremB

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

end Erdos385.TheoremB
