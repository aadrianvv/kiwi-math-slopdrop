import KiwiLean.Wave3_7LatticePoly
import Mathlib.Algebra.Polynomial.Degree.Support

/-! The period sequence, with coefficient functions defined on all integers.
The count concerns positive dilations, and every period is tested by divisibility. -/
namespace KiwiLean.Wave3_7
open Finset Set Polynomial
noncomputable section

/-- The last coefficient is positive and constant. For every other coefficient
the possible nonnegative translations are exactly the multiples of the requested
period, which asserts both periodicity and minimality. -/
def HasPeriodSequence {J : Type*} (P : Set (J → ℝ)) (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → ℤ → ℚ,
    (∀ k : ℕ, 0<k → ((dilatedLattice k P).ncard:ℚ) =
      ∑ j ∈ range (n+1), (k:ℚ)^j*c j (k:ℤ)) ∧
    (∃ v : ℚ, 0<v ∧ ∀ z, c n z=v) ∧
    ∀ j≤n, ∀ t : ℕ, (∀ z : ℤ, c j (z+t)=c j z) ↔ (if j=n then 1 else p j) ∣ t

private def extendPhase (p : ℕ) (f : ℕ → ℚ) (z : ℤ) := f ((z%(p:ℤ)).toNat)

private theorem phase_nat (p : ℕ) (f : ℕ → ℚ) (per : ∀ k, f (k+p)=f k) (k : ℕ) :
    extendPhase p f (k:ℤ) = f k := by
  have shifts (r m : ℕ) : f (r+p*m)=f r := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,per,ih]
  have h := shifts (k%p) (k/p)
  rw [Nat.mod_add_div] at h
  unfold extendPhase; rw [← Int.natCast_mod,Int.toNat_natCast]; exact h.symm

private theorem phase_periods (p : ℕ) (f : ℕ → ℚ)
    (h : ∀ t, (∀ k, f (k+t)=f k) ↔ p ∣ t) (t : ℕ) :
    (∀ z : ℤ, extendPhase p f (z+t)=extendPhase p f z) ↔ p ∣ t := by
  have per := (h p).mpr (dvd_refl _)
  constructor
  · intro he
    apply (h t).mp
    intro k
    simpa only [← Nat.cast_add,phase_nat p f per] using he (k:ℤ)
  · rintro ⟨m,rfl⟩ z
    simp [extendPhase,Int.add_mul_emod_self_left]

/-- Recover integer-indexed Ehrhart coefficients from an ordinary polynomial
plus natural-indexed periodic terms of strictly smaller degree. -/
theorem period_sequence_of_count {J} (P : Set (J → ℝ)) (n : ℕ) (p : ℕ → ℕ)
     (Q : ℚ[X]) (F : ℕ → ℕ → ℚ)
    (hr : ∀ j<n, ∀ t, (∀ k, F j (k+t)=F j k) ↔ p j ∣ t)
    (he : ∀ k : ℕ, 0<k → ((dilatedLattice k P).ncard:ℚ) =
      Q.eval (k:ℚ) + ∑ j ∈ range n, (k:ℚ)^j*F j k)
    (hd : Q.natDegree=n) (hc : 0<Q.coeff n) : HasPeriodSequence P n p := by
  let c (j : ℕ) (z : ℤ) := Q.coeff j + if j<n then extendPhase (p j) (F j) z else 0
  refine ⟨c,?_,⟨Q.coeff n,hc,fun z => by simp [c]⟩,?_⟩
  · intro k hk
    rw [he k hk,eval_eq_sum_range' (hd.trans_lt (Nat.lt_succ_self _))]
    simp only [c,mul_add,sum_add_distrib]
    congr 1
    · apply sum_congr rfl; intro j _; ring
    · rw [sum_range_succ]
      simp only [lt_irrefl,ite_false,mul_zero,add_zero]
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [ite_eq_left h,phase_nat _ _ ((hr j h _).mpr (dvd_refl _))]
  · intro j hj t
    by_cases h : j=n
    · subst j; simp [c]
    · have hlt : j<n := lt_of_le_of_ne hj h
      simpa [c,h,hlt] using phase_periods (p j) (F j) (hr j hlt) t

#print axioms period_sequence_of_count
end
end KiwiLean.Wave3_7
