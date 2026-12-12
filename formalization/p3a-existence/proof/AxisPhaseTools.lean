import DirectionalAxisPeriod
import IndependentPhaseAverage

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem sum_zero_nontrivial_has_negative {ι : Type*} (I : Finset ι) (f : ι→ℚ)
    (h : ∑ i∈I,f i=0) (hn : ∃ i∈I,f i≠0) : ∃ i∈I,f i<0 := by
  by_contra! hno
  obtain ⟨i,hi,hne⟩ := hn
  have H := Finset.sum_pos' hno ⟨i,hi,lt_of_le_of_ne (hno i hi) hne.symm⟩
  rw [h] at H
  exact lt_irrefl _ H

theorem negative_integral_multiple_le_neg_inverse (d z : ℤ) (hd : 0<d)
    (hz : (z:ℚ)/(d:ℚ)<0) :
    (z:ℚ)/(d:ℚ)≤ -(1/(d:ℚ)) := by
  have hdQ : (0:ℚ)<d := by exact_mod_cast hd
  have H : (z:ℚ)<0 := by
    by_contra! h
    exact (not_lt_of_ge (div_nonneg h hdQ.le)) hz
  have hn : z≤-1 := by
    have H' : z<0 := by exact_mod_cast H
    omega
  rw [←neg_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) hdQ.le

theorem sum_block_zero_multiple {A : Type*} [AddCommMonoid A]
    (p : ℕ) (f : ℕ→A) (T : ℕ) (h : ∀ t≥T,∑ j∈Finset.range p,f (t+j)=0)
    (q : ℕ) (hq : p∣q) (t : ℕ) (ht : T≤t) :
    ∑ j∈Finset.range q,f (t+j)=0 := by
  obtain ⟨k,rfl⟩ := hq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,zero_add]
    simpa only [add_assoc] using h (t+p*k) (ht.trans (Nat.le_add_right _ _))

theorem periodic_nonzero_phase_arbitrarily_late {A : Type*} [Zero A]
    (p : ℕ) (hp : 0<p) (f : ℕ→A) (T : ℕ) (h : ∀ t≥T,f (t+p)=f t)
    (t : ℕ) (ht : T≤t) : ∀ B : ℕ, ∃ s≥B, T≤s ∧ f s=f t := by
  intro B
  have H (k : ℕ) : f (t+k*p)=f t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←add_assoc,h _ (ht.trans (Nat.le_add_right _ _)),ih]
  exact ⟨t+B*p,(Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _),
    ht.trans (Nat.le_add_right _ _),H B⟩

#print axioms periodic_nonzero_phase_arbitrarily_late
end KiwiLean.P3a
