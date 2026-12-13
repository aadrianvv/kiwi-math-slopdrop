import KiwiLean.P4b.FBMQuarterLaw
import KiwiLean.P4b.BlockGrid

/-! A scale-uniform favorable initial endpoint and integrated endpoint
for the Brownian index. The endpoint and area are positively correlated. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real
noncomputable section

private def lowerMass := (gaussianReal 0 1).real (Iic (-8))

private theorem lowerMass_pos : 0 < lowerMass := by
  refine lt_of_le_of_ne measureReal_nonneg (Ne.symm ?_)
  intro hz
  have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero ((measureReal_eq_zero_iff).mp hz)
  simp at hv

private theorem normal_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hg : HasGaussianLaw X P) (hz : (∫ ω, X ω ∂P) = 0)
    {v z : ℝ} (hv : 0 < v) (he : (∫ ω, X ω * X ω ∂P) = v)
    (ht : √v * (-8) ≤ z) : lowerMass ≤ P.real {ω | X ω ≤ z} := by
  have hc : Var[X; P] = v := by
    rw [variance_eq_integral hg.aemeasurable,hz]
    simpa only [sub_zero,pow_two] using he
  have hm : P.map X = (gaussianReal 0 1).map (√v * ·) := by
    rw [hg.map_eq_gaussianReal,hz,hc,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    exact (Real.coe_toNNReal v hv.le).trans (Real.sq_sqrt hv.le).symm
  change lowerMass ≤ P.real (X ⁻¹' Iic z)
  rw [← map_measureReal_apply_of_aemeasurable hg.aemeasurable measurableSet_Iic,hm,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  exact measureReal_mono (fun _ hx ↦
    (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg v)).trans ht)

theorem area_barrier (F : FBM (1/2)) :
    ∃ α : ℝ, 0 < α ∧ ∀ r : ℝ, 0 < r →
      α ≤ F.μ.real {ω | F.B r ω ≤ -(4*√r) ∧ F.area ω r ≤ -(4*r*√r)} := by
  refine ⟨lowerMass * lowerMass, mul_pos lowerMass_pos lowerMass_pos, ?_⟩
  intro r hr
  have h₁ := normal_lower (F.gaussian.hasGaussianLaw_eval r) (F.centered r)
    hr (F.brownian_second hr.le le_rfl) (z := -(4*√r)) (by linarith [Real.sqrt_nonneg r])
  have ha : r * √r / 2 ≤ √(r^3/3) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,mul_pow,Real.sq_sqrt hr.le]
    nlinarith [show 0 ≤ r^3 by positivity]
  have h₂ := normal_lower (F.area_law hr) (F.area_centered hr)
    (by positivity) (F.brownian_area_second hr) (z := -(4*r*√r)) (by linarith)
  refine (mul_le_mul h₁ h₂ lowerMass_pos.le measureReal_nonneg).trans ?_
  have hi := Gauss.finite_blocks (F.pair_gaussian hr) (F.pair_centered hr)
    (F.pair_second hr) (fun _ : Unit ↦ false) (fun _ : Unit ↦ true)
    (fun _ ↦ -(4*√r)) (fun _ ↦ -(4*r*√r))
  simpa [pair] using hi

#print axioms area_barrier
end
end KiwiLean.P4b.FBM
