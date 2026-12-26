import KiwiLean.R033.SechColumn
import KiwiLean.P4b.GridPersistence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Strictly positive zero-level persistence on every finite interval for the actual stationary sech path law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem sech_survival_pos (L:PathLaw stationary) {T:ℝ} (hT:0≤T):
    0 < survival L.samples L.μ T:=by
  obtain ⟨n,hn⟩:=sech_high_barrier L T
  let := (Set.nonempty_Icc.mpr hT).to_subtype
  obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq (↥(Icc 0 T))
  have ht:=grid_tendsto (μ:=L.μ) (X:=L.samples) L.meas (ae_of_all _ L.cont) hz
  let a:ℝ:=(cosh (T/2))⁻¹
  have ha:0 < a:=inv_pos.mpr (cosh_pos _)
  apply pos_of_mul_pos_right _ (exp_pos (((n:ℝ)/a)^2)).le
  refine lt_of_lt_of_le (pow_pos hn 2) (ge_of_tendsto (ht.const_mul (exp (((n:ℝ)/a)^2))) ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  let t:↥(prefixes z m)→ℝ:=fun i=>i
  have ht' (i):t i∈Icc 0 T:=by
    obtain ⟨k,_,hk⟩:=Finset.mem_image.mp i.property
    change (i:ℝ)∈Icc 0 T;rw [←hk];exact (z k).property
  let j:↥(prefixes z m):=⟨z 0,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)⟩
  have hu (i):a≤stationary (t i) (t j):=by
    apply inv_anti₀ (cosh_pos _)
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (show 0≤T/2 by positivity)]
    exact abs_le.mpr ⟨by linarith only [(ht' i).1,(ht' j).2],by linarith only [(ht' i).2,(ht' j).1]⟩
  have he:=orthant_column_cost (C:=0) (L.grid t) j (by simp [stationary]) ha (Nat.cast_nonneg n) le_rfl hu
  simp only [add_zero,neg_zero] at he
  rw [←orthant_law (gaussian_grid L.gaussian t).aemeasurable] at he
  exact (pow_le_pow_left₀ hn.le (measureReal_mono (μ:=L.μ) (fun ω hw i=>hw (t i) (ht' i))) 2).trans he
#print axioms sech_survival_pos
end KiwiLean.R033
