import KiwiLean.S0003.BallSimilarity
/-! Genuine physical changes of variables on the two-ball chart (or any
measurable chart subdomain); no radial or compact-support hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

def physicalImage (a:H) (ρ:ℝ) (A:Set H):Set H:=(fun x:H=>a+ρ • x) '' A

theorem physical_set_integral (μ:Measure H) [μ.IsAddHaarMeasure] (a:H) {ρ:ℝ} (rp:0<ρ)
    (A:Set H) (ma:MeasurableSet A) (g:H→ℝ):
    (∫x in A,g (a+ρ • x) ∂μ)=(ρ^Module.finrank ℝ H)⁻¹*(∫y in physicalImage a ρ A,g y ∂μ):=by
  let e:H≃ₜH := (Homeomorph.smul (Units.mk0 ρ rp.ne')).trans (Homeomorph.addLeft a)
  have im:physicalImage a ρ A=e '' A:=rfl
  have mi:MeasurableSet (physicalImage a ρ A):=im ▸ e.toMeasurableEquiv.measurableEmbedding.measurableSet_image' ma
  let K: H→ℝ := (physicalImage a ρ A).indicator g
  have i:(A.indicator (fun x:H=>g (a+ρ • x)))=(fun x=>K (a+ρ • x)):=by
    funext x
    have m:(a+ρ • x)∈physicalImage a ρ A ↔ x∈A :=e.injective.mem_set_image
    by_cases h:x∈A
    · simp only [K,indicator_of_mem h,indicator_of_mem (m.mpr h)]
    · simp only [K,indicator_of_notMem h,indicator_of_notMem (m.not.mpr h)]
  calc
    _ = ∫x,K (a+ρ • x) ∂μ := by rw [←integral_indicator ma,i]
    _ = (ρ^Module.finrank ℝ H)⁻¹*(∫x,K (a+x) ∂μ):=
      μ.integral_comp_smul_of_nonneg (fun z:H=>K (a+z)) ρ (hR:=rp.le)
    _ = _ :=by rw [integral_add_left_eq_self K a,integral_indicator mi]

theorem physical_set_energy (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (dim:Module.finrank ℝ H=β+2) (F:H→ℝ) (zz:Differentiable ℝ F) (a:H) {ρ:ℝ} (rp:0<ρ)
    (A:Set H) (ma:MeasurableSet A) :
    (∫x in physicalImage a ρ A,‖fderiv ℝ F x‖^2 ∂μ)=ρ^β*(∫z in A,‖fderiv ℝ (pullToUnit F a ρ) z‖^2 ∂μ) :=by
  have eq (z:H):‖fderiv ℝ (pullToUnit F a ρ) z‖^2=ρ^2*‖fderiv ℝ F (a+ρ • z)‖^2:=by
    rw [pullToUnit_deriv F zz a ρ z,norm_smul,Real.norm_eq_abs,abs_of_pos rp,mul_pow]
  simp_rw [eq]
  rw [integral_const_mul,physical_set_integral μ a rp A ma (fun x:H=>‖fderiv ℝ F x‖^2),dim,pow_add]
  field_simp

#print axioms physical_set_integral
#print axioms physical_set_energy
end KiwiLean.S0003
