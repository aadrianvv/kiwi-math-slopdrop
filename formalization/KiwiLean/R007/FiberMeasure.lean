import Mathlib.Probability.UniformOn
import Mathlib.Tactic
/-! An actual conditional measure, not just equal-weight formal symbols:
constant atoms on a finite fiber condition exactly to the uniform law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
variable {Ω:Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
theorem finite_constant_atoms (μ:Measure Ω)(c:ℝ≥0∞)(s:Finset Ω)
    (h:∀x∈s,μ {x}=c):μ (s:Set Ω)=(s.card:ℝ≥0∞)*c:=by
  calc μ (s:Set Ω) = ∑x∈s, μ {x} := sum_measure_singleton.symm
       _ = ∑_x∈s,c := Finset.sum_congr rfl h
       _ = _ := by simp [nsmul_eq_mul]
theorem cond_constant_atoms (μ:Measure Ω)(s:Set Ω)(hs:s.Finite)(c:ℝ≥0∞)
    (c0:c≠0)(ct:c≠⊤)(h:∀x∈s,μ {x}=c):cond μ s=uniformOn s := by
  classical
  have mass (t:Set Ω)(ht:t⊆s) : μ t=Measure.count t*c := by
    have H:=hs.subset ht
    have E:=finite_constant_atoms μ c H.toFinset (fun x hx=>h x (ht (H.mem_toFinset.mp hx)))
    simpa only [H.coe_toFinset,Measure.count_apply_finite t H] using E
  ext t _
  rw [cond_apply hs.measurableSet,uniformOn,cond_apply hs.measurableSet,
    mass s (Set.Subset.refl _),mass _ Set.inter_subset_left,
    ENNReal.mul_inv (Or.inr ct) (Or.inr c0)]
  calc _ = (Measure.count s)⁻¹*Measure.count (s∩t)*(c⁻¹*c) := by ac_rfl
       _ = _ := by rw [ENNReal.inv_mul_cancel c0 ct,mul_one]
#print axioms cond_constant_atoms
end KiwiLean.R007