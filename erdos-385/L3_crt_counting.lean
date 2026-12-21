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

end Erdos385.TheoremB
