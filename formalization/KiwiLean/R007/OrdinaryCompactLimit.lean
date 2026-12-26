import KiwiLean.R007.OrdinaryCompactSoftPrice
import KiwiLean.R007.OrdinaryFamilyLimit
import KiwiLean.R007.RandomizedRawMarks

/-! A sequence-independent limit of the actual retained two-end
probability. The same constant works uniformly for every threshold
between the weak and shifted integer comparisons, with either sign. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

theorem ordinary_compact_price_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {K : ℕ} (kp : 0 < K) {a D η θ : ℝ} (ap : 0 < a) (au : a < 1)
    (dp : 0 ≤ D) (hp : 0 < η) (tp : 0 < θ) :
    ∃ c : ℝ, OrdinaryFamilyLimit (ordinaryCompactPrice J K a D η) θ c := by
  apply ordinary_family_approximation
  intro ε ep
  obtain ⟨j,p,L,v,A,B,su,sv,ma,mb,S⟩ :=
    ordinary_compact_soft_approximation law kp ap au dp η (half_pos ep) tp
  let f := ordinaryFixedPrice J L D η v A B
  have lim : ∀ T : ℕ → ℝ, Tendsto T atTop atTop → ∃ d : ℝ, Tendsto (f ∘ T) atTop (𝓝 d) := by
    intro T hT
    exact actual_randomized_endpoint_limits (ordinaryCapLaw P j) law dp hp (entranceLoad j) v
      su sv ma mb T hT
  obtain ⟨d,hd⟩ := common_cap_sequence_limit lim
  refine ⟨d,?_⟩
  intro m M ml cap heat
  have G := hd _ (ordinary_side_log_tendsto ml)
  filter_upwards [S ml cap heat,Metric.tendsto_nhds.mp G _ (half_pos ep)] with n approx bound
  intro b hb
  rw [Real.dist_eq] at bound
  exact (abs_sub_le _ _ _).trans ((add_le_add (approx b hb) bound.le).trans_eq (add_halves ε))

#print axioms ordinary_compact_price_limit
end KiwiLean.R007.Gaussian
