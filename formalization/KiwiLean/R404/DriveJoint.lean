import KiwiLean.R404.DriveWeak
import KiwiLean.R404.DriveProduct

/-! Joint Gaussian convergence follows from the compensated identity
for every deterministic linear combination and coordinate clock bounds. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open ProbabilityTheory WithLp
open scoped RealInnerProductSpace
local notation "crit" => siteLaw critical

variable {ι : Type} [Fintype ι]

theorem joint_boost {X : ι → Config → ℝ × ℝ} {S : ι → ℝ}
    (m : ∀ i, Measurable (X i)) (hi : ∀ i ω, (X i ω).2 ≤ S i) (t : EuclideanSpace ℝ ι) :
    charFun ((jointLaw X m S) : Measure (EuclideanSpace ℝ ι)) t =
      (∏ i, Complex.exp (-3*(t i:ℂ)^2*S i)) *
        ∫ ω, ∏ i, factor (t i) (X i ω).1 (X i ω).2 ∂crit := by
  rw [charFun_apply]
  change (∫ x, Complex.exp (↑⟪x,t⟫ * Complex.I)
    ∂((crit).prod (Measure.pi (fun _ : ι => gaussianReal 0 1))).map (jointly X S)) = _
  have cm := jointly_measurable m S
  rw [integral_map cm.aemeasurable (by fun_prop),integral_prod,← integral_const_mul]
  · congr 1
    ext ω
    exact integrate_normal ω (fun i => hi i ω) t
  apply Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
  exact Eventually.of_forall fun p => by simp [Complex.norm_exp]

def independent (D : ι → ℝ) : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨(Measure.pi (fun i => (normal (D i) : Measure ℝ))).map (toLp 2),
    (Measure.isProbabilityMeasure_map_iff
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable).mpr inferInstance⟩

theorem independent_char {D : ι → ℝ} (p : ∀ i, 0 ≤ D i) (t : EuclideanSpace ℝ ι) :
    charFun ((independent D) : Measure (EuclideanSpace ℝ ι)) t =
      ∏ i, Complex.exp (-3*(t i:ℂ)^2*D i) := by
  change charFun ((Measure.pi (fun i => (normal (D i) : Measure ℝ))).map (toLp 2)) t = _
  rw [charFun_pi]
  exact Finset.prod_congr rfl fun i _ => normal_char (p i) (t i)

theorem joint_limit (X : ℕ → ι → Config → ℝ × ℝ) (m : ∀ n i, Measurable (X n i))
    (S : ℕ → ι → ℝ) (hi : ∀ n i ω, (X n i ω).2 ≤ S n i)
    {D : ι → ℝ} (dp : ∀ i, 0 ≤ D i) (endpt : ∀ i, Tendsto (fun n => S n i) atTop (𝓝 (D i)))
    (comp : ∀ t : ι → ℝ, Tendsto (fun n =>
      ∫ ω, ∏ i, factor (t i) (X n i ω).1 (X n i ω).2 ∂crit) atTop (𝓝 1)) :
    Tendsto (fun n => jointLaw (X n) (m n) (S n)) atTop (𝓝 (independent D)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  rw [independent_char dp]
  simp_rw [joint_boost (m _) (hi _) t]
  have first : Tendsto (fun n => ∏ i, Complex.exp (-3*(t i:ℂ)^2*S n i))
      atTop (𝓝 (∏ i, Complex.exp (-3*(t i:ℂ)^2*D i))) := by
    apply tendsto_finsetProd
    intro i _
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _ |>.comp (endpt i)).const_mul (-3*(t i:ℂ)^2))
  simpa only [mul_one] using first.mul (comp t)

#print axioms joint_limit

end
end KiwiLean.R404.Triangular.Drive
