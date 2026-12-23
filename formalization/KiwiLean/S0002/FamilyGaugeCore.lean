import KiwiLean.S0002.FamilyHessian
import KiwiLean.S0002.GaugeCriterion
import KiwiLean.S0002.GaugeRadialNorm

/-! Uniform true norm balls along the entire explicit octahedral interpolation.
No convexity is assumed of intermediate radial graphs. -/
set_option maxHeartbeats 20000
namespace KiwiLean.S0002.FamilyHessian
open PhysicalFourier Real Set NormedSpace Filter
open scoped Topology ContDiff
noncomputable section

def familyGauge (F : ℝ×E→ℝ) (ε s : ℝ) (x : E) := ‖x‖*Real.exp (-ε*F (s,NormedSpace.normalize x))

theorem familyGauge_nonneg (F : ℝ×E→ℝ) (ε s : ℝ) (x : E) : 0≤familyGauge F ε s x := by unfold familyGauge;positivity
theorem familyGauge_zero (F : ℝ×E→ℝ) (ε s : ℝ) (x : E) : familyGauge F ε s x=0 ↔ x=0 := by simp [familyGauge]
theorem familyGauge_hom (F : ℝ×E→ℝ) (even : ∀s x,F (s,-x)=F (s,x)) (ε s t : ℝ) (x : E) :
    familyGauge F ε s (t•x)=|t| * familyGauge F ε s x :=
  Pullback.gauge_abs_hom (fun x=>F (s,x)) (even s) ε t x

theorem familyEnergy_eq (F : ℝ×E→ℝ) (ε s : ℝ) (x : E) : energyAt F ε s x=(familyGauge F ε s x)^2/2 := by
  unfold energyAt familyGauge
  rw [mul_pow,←Real.exp_nat_mul]
  rw [show -2*ε*F (s,NormedSpace.normalize x)=(2:ℝ)*(-ε*F (s,NormedSpace.normalize x)) by ring]
  push_cast;ring

theorem family_norm_triangle (F : ℝ×E→ℝ) (smooth : ContDiff ℝ 2 F)
    (even : ∀s x,F (s,-x)=F (s,x)) : ∀ᶠ ε : ℝ in 𝓝 0,∀s∈Icc (0:ℝ) 1,∀x y : E,
      familyGauge F ε s (x+y)≤familyGauge F ε s x+familyGauge F ε s y := by
  filter_upwards [energy_uniform_strong F smooth] with ε hε
  intro s hs
  let Q := energyAt F ε s
  have pos (x : E) (hx : x≠0) : 0<Q x := by
    have p := (norm_pos_iff.mpr hx);dsimp [Q,energyAt];positivity
  have cont (x : E) (hx : x≠0) : ContinuousAt Q x := by
    have cn : ContinuousAt NormedSpace.normalize x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
    exact ((continuous_norm.continuousAt.pow 2).div_const 2).mul
      ((continuousAt_const.mul (smooth.continuous.continuousAt.comp (continuousAt_const.prodMk cn))).rexp)
  have scale (t : ℝ) (x : E) : Q (t•x)=t^2*Q x := by
    dsimp [Q];rw [familyEnergy_eq,familyEnergy_eq,familyGauge_hom F even,mul_pow,sq_abs];ring
  have convex := GaugeCriterion.energy_convex Q pos cont scale (hε s hs)
  have sublevel : {x : E | Q x≤1/2}={x : E | familyGauge F ε s x≤1} := by
    rw [←GaugeConvex.squared_sublevel (familyGauge F ε s) (familyGauge_nonneg F ε s)]
    ext x;change energyAt F ε s x≤1/2 ↔ (familyGauge F ε s x)^2≤1
    rw [familyEnergy_eq];constructor <;> intro k <;> linarith
  have unit : Convex ℝ {x : E | familyGauge F ε s x≤1} := by
    rw [←sublevel];simpa using convex.convex_le (1/2:ℝ)
  exact GaugeConvex.triangle_of_convex_unit (familyGauge F ε s) (familyGauge_nonneg F ε s)
    (familyGauge_zero F ε s) (fun t x ht ↦ by rw [familyGauge_hom F even,abs_of_nonneg ht]) unit

#print axioms family_norm_triangle
end
end KiwiLean.S0002.FamilyHessian
