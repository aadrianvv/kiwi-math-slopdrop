import KiwiLean.R007.PinUnitSupport
import KiwiLean.R007.GaussianBlockPrice
/-! An actual finite white-noise interval, never a conditional approximation. A
single constant works for every outside monitoring set, width-one subinterval,
nonnegative baseline threshold there, and every window length T≥1. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law
omit [IsProbabilityMeasure P] in
theorem finite_covariance_nonnegative (T s t : ℝ) :
    0 ≤ cov[⇑(J (interior T s)),⇑(J (interior T t));P] := by
  rw [eval_cov law,interior,interior,restricted_inner]
  exact integral_nonneg fun x => mul_nonneg (cusp_pos _).le (cusp_pos _).le

theorem finite_interval_block_cost : ∃ c : ℝ, 0≤c ∧ ∀ {s T : ℝ}, 0≤s → s+1≤T →
    ∀ {ι κ : Type} [Countable ι] [Countable κ] (t : ι → ℝ) (x : κ → ℝ)
      (b : ι → ℝ) (k : κ → ℝ), (∀ j, x j ∈ Icc 0 1) → (∀ j, 0 ≤ k j) →
    let A := {w | ∀ i, J (interior T (t i)) w ≤ b i}
    let B := fun d : ℝ => {w | ∀ j, J (interior T (s+x j)) w ≤ k j+d}
    (∀ e : ℝ, 0≤e → P.real (A ∩ B e) ≤ exp (c*min e 1)*P.real (A ∩ B 0)) ∧
    (∀ e : ℝ, 0≤e → e≤1 → P.real (A ∩ B 0)-P.real (A ∩ B (-e)) ≤ c*e*P.real (A ∩ B 0)) := by
  obtain ⟨p,hp,p1,support⟩ := uniform_unit_support law
  refine ⟨-log p,neg_nonneg.mpr (log_nonpos hp.le p1),?_⟩
  intro s T hs hT ι κ _ _ t x b k hx hk
  let v := fun t => interior T t
  let u := fun j => s+x j
  have one := support hs hT x hx
  constructor
  · intro e he
    exact gaussian_block_price (eval_process law v) (fun _ => eval_meas J _) (fun _ => eval_mean law _)
      (finite_covariance_nonnegative law T) t u b k hk hp p1 he one
  · intro e he le
    exact gaussian_block_band (eval_process law v) (fun _ => eval_meas J _) (fun _ => eval_mean law _)
      (finite_covariance_nonnegative law T) t u b k hk hp he le one
#print axioms finite_covariance_nonnegative
#print axioms finite_interval_block_cost
end KiwiLean.R007.Gaussian
