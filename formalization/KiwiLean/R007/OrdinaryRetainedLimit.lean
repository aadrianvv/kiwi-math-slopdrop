import KiwiLean.R007.OrdinaryRetainedApproximation
import KiwiLean.R007.OrdinaryCompactLimit

/-! The retained price of all original comparisons has a common limiting
constant. The wall height is fixed, while the integer side, temperature
and threshold sequences may vary independently within their bounds. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

theorem ordinary_retained_price_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r D θ : ℝ} (ar : 1 / sqrt 2 < r) (r1 : r < 1) (br : packetGain < r)
    (dp : 0 ≤ D) (tp : 0 < θ) :
    ∃ c : ℝ, OrdinaryFamilyLimit (ordinaryRetainedPrice J D (-log r)) θ c := by
  apply ordinary_family_approximation
  intro ε ep
  have rp : 0 < r := (by positivity : 0 < (1:ℝ)/sqrt 2).trans ar
  obtain ⟨K,a,kp,ap,au,S⟩ := ordinary_retained_approximation law ar r1 br dp (half_pos ep)
  obtain ⟨c,H⟩ := ordinary_compact_price_limit law kp ap au dp (neg_pos.mpr (log_neg rp r1)) tp
  refine ⟨c,?_⟩
  intro m M ml cap heat
  filter_upwards [ml.eventually S,cap,H ml cap heat _ (half_pos ep)] with n approx lim good
  intro b bound
  exact (abs_sub_le _ _ _).trans ((add_le_add (approx _ lim b bound) (good b bound)).trans_eq (add_halves ε))

#print axioms ordinary_retained_price_limit
end KiwiLean.R007.Gaussian
