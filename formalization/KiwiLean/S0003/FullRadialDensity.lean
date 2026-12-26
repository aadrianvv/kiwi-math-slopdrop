import KiwiLean.S0003.RadialJacobian
import KiwiLean.S0003.TriangularMetric

/-! Full scalar density of the pulled-back energy of the radial
Newtonian profile, including the actual squared tangential gradient.
The tangential term has zero first derivative at δ=0. -/
namespace KiwiLean.S0003
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def angularMultiplier (r c f δ : ℝ) (g : E) :=
  1+δ^2*‖g‖^2/((r+δ*c*f)/r)^2

def radialEnergyDensity (k : ℕ) (r c cp f β δ : ℝ) (g : E) :=
  (β^2/(2*r^(2*k)))*radialCoefficient k r c cp f δ*angularMultiplier r c f δ g

theorem radialEnergyDensity_actual (k : ℕ) (r c cp f β δ : ℝ) (g : E)
    (hr : 0 < r) (ha : 1+δ*cp*f≠0) (hc : r+δ*c*f≠0) :
    radialEnergyDensity k r c cp f β δ g =
      (r+δ*c*f)^k*(1+δ*cp*f)/2 *
        ((radialGrad (1+δ*cp*f) (-β/r^k))^2 +
        ‖tangentialGrad (1+δ*cp*f) ((r+δ*c*f)/r) (-β/r^k) (δ • g)‖^2) := by
  have hc' : (r+δ*c*f)/r≠0 := div_ne_zero hc hr.ne'
  rw [pulled_gradient_energy _ _ _ _ ha hc',norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold radialEnergyDensity radialCoefficient angularMultiplier
  field_simp [hr.ne',ha,hc]
  ring

omit [InnerProductSpace ℝ E] in
theorem angularMultiplier_deriv_zero (r c f : ℝ) (g : E) (hr : 0 < r) :
    HasDerivAt (fun δ => angularMultiplier r c f δ g) 0 0 := by
  have hc : HasDerivAt (fun δ : ℝ => (r+δ*c*f)/r) (c*f/r) 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const c).mul_const f).const_add r).div_const r
  have hnum : HasDerivAt (fun δ : ℝ => δ^2*‖g‖^2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).mul_const (‖g‖^2)
  have he := (hnum.div (hc.pow 2) (by simp [hr.ne'])).const_add 1
  simpa [angularMultiplier,hr.ne'] using he

omit [InnerProductSpace ℝ E] in
theorem full_radial_density_deriv (k : ℕ) (r c cp f β : ℝ) (g : E) (hr : 0 < r) :
    HasDerivAt (fun δ => radialEnergyDensity k r c cp f β δ g)
      (β^2/2*f*((k:ℝ)*c/r^(k+1)-cp/r^k)) 0 := by
  have hr' := weighted_radialCoefficient_deriv k r c cp f β hr
  have h := hr'.mul (angularMultiplier_deriv_zero r c f g hr)
  convert h using 1
  · rfl
  · simp [angularMultiplier,hr.ne']

#print axioms radialEnergyDensity_actual
#print axioms angularMultiplier_deriv_zero
#print axioms full_radial_density_deriv
end
end KiwiLean.S0003
