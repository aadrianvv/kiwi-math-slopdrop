import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- A common scalar acting on a finite nonzero state vector by combinations
with algebraic-integer coefficients is an algebraic integer. -/
theorem finite_state_eigenvalue_isIntegral {ι κ : Type*} [Finite ι] [Fintype κ]
    (a : ℂ) (v : ι → ℂ) (hV : ∃ i,v i ≠ 0) (c : ι → κ → ℂ) (δ : ι → κ → ι)
    (hc : ∀ i j, IsIntegral ℤ (c i j))
    (h : ∀ i, a * v i = ∑ j, c i j * v (δ i j)) :
    IsIntegral ℤ a := by
  let R := integralClosure ℤ ℂ
  let N := Submodule.span R (Set.range v)
  have hN : N ≠ ⊥ := by
    obtain ⟨i,hi⟩ := hV
    intro he
    have H : v i ∈ N := Submodule.subset_span (Set.mem_range_self i)
    rw [he,Submodule.mem_bot] at H
    exact hi H
  have hf : N.FG := Submodule.fg_span (Set.finite_range v)
  apply isIntegral_trans (A := R) a
  apply isIntegral_of_smul_mem_submodule N hN hf a
  intro z hz
  change a * z ∈ N
  refine Submodule.span_induction (p := fun z _ => a*z ∈ N) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    rw [h]
    apply Submodule.sum_mem
    intro j _
    let C : R := ⟨c i j,hc i j⟩
    exact N.smul_mem C (Submodule.subset_span (Set.mem_range_self (δ i j)))
  · simpa only [mul_zero] using N.zero_mem
  · intro x y _ _ hx hy
    rw [mul_add]
    exact N.add_mem hx hy
  · intro b x _ hx
    rw [Algebra.smul_def,mul_left_comm,←Algebra.smul_def]
    exact N.smul_mem b hx

#print axioms finite_state_eigenvalue_isIntegral
end KiwiLean.P3a
