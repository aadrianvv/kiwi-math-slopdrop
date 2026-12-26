import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
/-! Multiplicity cost in the true physical Dirichlet integral rather than
a bound by the growing number of mesh cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set Filter
open scoped Classical
variable {X ι:Type*} [MeasurableSpace X]

theorem finite_overlap_energy (ν:Measure X) (A:Finset ι) (U:ι→Set X)
    (meas:∀i∈A,MeasurableSet (U i)) {k:ℕ}
    (mult:∀x,(A.filter (fun i=>x∈U i)).card≤k)
    (h:X→ℝ) (hi:Integrable h ν) (nn:∀x,0≤h x):
    (∑i∈A,∫x in U i,h x ∂ν)≤(k:ℝ)*(∫x,h x ∂ν):=by
  classical
  let g:=fun i:ι=>(U i).indicator h
  have intg:∀i∈A,Integrable (g i) ν:=fun i a=>hi.indicator (meas i a)
  have read:(∑i∈A,∫x in U i,h x ∂ν)=∫x,∑i∈A,g i x ∂ν:=by
    rw [integral_finsetSum A intg]
    exact Finset.sum_congr rfl fun i a=>(integral_indicator (meas i a)).symm
  rw [read,←integral_const_mul]
  apply integral_mono (integrable_finsetSum A intg) (hi.const_mul _)
  intro x
  have same:(∑i∈A,g i x)=((A.filter fun i=>x∈U i).card:ℝ)*h x:=by
    calc
      _ = ∑i∈A,(if x∈U i then (1:ℝ) else 0)*h x:=by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hx:x∈U i <;> simp [g,hx]
      _ = _ :=by rw [←Finset.sum_mul,Finset.sum_boole]
  change (∑i∈A,g i x) ≤ (k:ℝ)*h x
  rw [same]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mult x) (nn x)

#print axioms finite_overlap_energy
end KiwiLean.S0003
