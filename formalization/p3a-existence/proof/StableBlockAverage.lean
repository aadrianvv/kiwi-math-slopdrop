import BalancedProgressionAverage

namespace KiwiLean.P3a
open scoped BigOperators Classical

def StableBlockAverage (p : ℕ) (f : ℕ→ℤ) (A : ℚ) : Prop :=
  ∃ T : ℕ, ∀ t≥T,
    ((∑ j∈Finset.range p,f (t+j):ℤ):ℚ)=p*A

theorem StableBlockAverage.unique {p : ℕ} (hp : 0<p) {f A B}
    (hA : StableBlockAverage p f A) (hB : StableBlockAverage p f B) : A=B := by
  obtain ⟨ta,ha⟩ := hA
  obtain ⟨tb,hb⟩ := hB
  have H := (ha (max ta tb) (le_max_left _ _)).symm.trans (hb _ (le_max_right _ _))
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne') H

theorem StableBlockAverage.widen {p : ℕ} {f A} (h : StableBlockAverage p f A)
    (q : ℕ) (hq : p∣q) : StableBlockAverage q f A := by
  obtain ⟨k,rfl⟩ := hq
  obtain ⟨T,hT⟩ := h
  refine ⟨T,fun t hle => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,Nat.cast_add,Int.cast_add,ih]
    have H := hT (t+p*k) (hle.trans (Nat.le_add_right _ _))
    simp only [←add_assoc] at H ⊢
    rw [H]
    push_cast
    ring

theorem StableBlockAverage.add {p : ℕ} {f g A B}
    (hf : StableBlockAverage p f A) (hg : StableBlockAverage p g B) :
    StableBlockAverage p (fun t => f t+g t) (A+B) := by
  obtain ⟨Tf,hTf⟩ := hf
  obtain ⟨Tg,hTg⟩ := hg
  refine ⟨max Tf Tg,fun t ht => ?_⟩
  rw [Finset.sum_add_distrib,Int.cast_add,hTf _ ((le_max_left _ _).trans ht),
    hTg _ ((le_max_right _ _).trans ht),mul_add]

theorem StableBlockAverage.sum {p : ℕ} {ι : Type*} (I : Finset ι) (f : ι→ℕ→ℤ)
    (A : ι→ℚ) (h : ∀ i∈I,StableBlockAverage p (f i) (A i)) :
    StableBlockAverage p (fun t => ∑ i∈I,f i t) (∑ i∈I,A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,fun _ _ => by simp⟩
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem StableBlockAverage.of_eventually_eq {p : ℕ} {f g A}
    (h : StableBlockAverage p f A) (he : ∃ T : ℕ,∀ t≥T,g t=f t) :
    StableBlockAverage p g A := by
  obtain ⟨T,hT⟩ := h
  obtain ⟨U,hU⟩ := he
  refine ⟨max T U,fun t ht => ?_⟩
  have H : (∑ j∈Finset.range p,g (t+j))=∑ j∈Finset.range p,f (t+j) := by
    exact Finset.sum_congr rfl (fun j _ => hU _ ((le_max_right _ _).trans (ht.trans (Nat.le_add_right _ _))))
  rw [H,hT _ ((le_max_left _ _).trans ht)]

theorem StableBlockAverage.shift {p : ℕ} {f A}
    (h : StableBlockAverage p f A) (k : ℕ) :
    StableBlockAverage p (fun t => f (t-k)) A := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T+k,fun t ht => ?_⟩
  have he (j : ℕ) : t+j-k=t-k+j := by omega
  simp only [he]
  exact hT _ (by omega)

theorem StableBlockAverage.const (p : ℕ) (c : ℤ) :
    StableBlockAverage p (fun _ => c) (c:ℚ) := by
  refine ⟨0,fun _ _ => ?_⟩
  simp

theorem StableBlockAverage.mul_const {p : ℕ} {f A} (h : StableBlockAverage p f A) (c : ℤ) :
    StableBlockAverage p (fun t => c*f t) ((c:ℚ)*A) := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T,fun t ht => ?_⟩
  rw [←Finset.mul_sum,Int.cast_mul,hT _ ht]
  ring

#print axioms StableBlockAverage.shift
end KiwiLean.P3a
