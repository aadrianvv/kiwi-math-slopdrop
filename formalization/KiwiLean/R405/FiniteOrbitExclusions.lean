import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace KiwiLean.R405
open Set Function MeasureTheory

/-- On a finite-to-one original map only finitely many starting points
encounter a finite marked or pole set in a fixed number of iterates. -/
theorem finite_orbit_exclusions {X:Type*} {g:X→X}
    (fib:∀ y, (g ⁻¹' {y}).Finite) {B:Set X} (fin:B.Finite) (n:ℕ) :
    {x | ∃ j≤n,(g^[j]) x∈B}.Finite := by
  induction n with
  | zero =>
    convert fin using 1
    ext x
    simp
  | succ n ih =>
    have F : (g ⁻¹' {x | ∃j≤n,(g^[j]) x∈B}).Finite :=
      Finite.preimage' ih (fun y _=>fib y)
    have H : {x | ∃j≤n+1,(g^[j]) x∈B} = B ∪ (g ⁻¹' {x | ∃j≤n,(g^[j]) x∈B}) := by
      ext x
      simp only [mem_ofPred_eq,mem_union,mem_preimage]
      constructor
      · rintro ⟨j,hj,hx⟩
        cases j with
        | zero => exact Or.inl hx
        | succ j => exact Or.inr ⟨j,Nat.le_of_succ_le_succ hj,by simpa only [iterate_succ_apply] using hx⟩
      · rintro (hx|⟨j,hj,hx⟩)
        · exact ⟨0,Nat.zero_le _,hx⟩
        · exact ⟨j+1,Nat.succ_le_succ hj,by simpa only [iterate_succ_apply] using hx⟩
    rw [H]
    exact fin.union F

/-- Pulling the finite bad orbit through an injective actual coordinate arc
removes only finitely many real times, hence no mass in the physical
Lebesgue path integral. -/
theorem almost_everywhere_regular_orbit {X:Type*} {g:X→X}
    (fib:∀ y,(g ⁻¹' {y}).Finite) {B:Set X} (fin:B.Finite) (n:ℕ)
    (γ:ℝ→X) (inj:Injective γ) :
    ∀ᵐ t ∂volume, ∀ j≤n,(g^[j]) (γ t)∉ B := by
  have H := (finite_orbit_exclusions fib fin n).preimage inj.injOn
  have Z : volume (γ ⁻¹' {x | ∃j≤n,(g^[j]) x∈B})=0 := H.measure_zero _
  apply (ae_iff).mpr
  have E : {t:ℝ | ¬∀ j≤n,(g^[j]) (γ t)∉ B} =
      γ ⁻¹' {x | ∃j≤n,(g^[j]) x∈B} := by
    ext t
    simp
  rw [E]
  exact Z

#print axioms finite_orbit_exclusions
#print axioms almost_everywhere_regular_orbit
end KiwiLean.R405
