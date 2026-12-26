import KiwiLean.R007.OrdinaryCompactLimit
import KiwiLean.R007.ExactQuarterOrthant

/-! A common normalization for marked events on a retained wall.
The approximation criterion allows the two end tests to change as the
target precision improves. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox
open scoped ENNReal Topology

def markedPrice {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (D η : ℝ) {m : ℕ} {M : ℝ} (mp : 0 < M)
    (E : Set (ArrayPair m)) : ℝ :=
  if h : 0 < m ∧ (m:ℝ) ≤ M then
    let T := log ((m : ℝ)+1)
    let Q := (((P.restrict (ordinarySoftWall J T D η)).prod P).prod P).prod (permanentUniforms m)
    let F := fun z => (permanentGibbsPair J h.1 mp h.2 z).swap
    Q.real (F ⁻¹' E) / softMass P J T D η
  else 0

theorem marked_price_div {x y z ε : ℝ} (z0 : 0 ≤ z) (ep : 0 < ε)
    (approx : |x - y| ≤ ε * z) : |x / z - y / z| ≤ ε := by
  rw [← sub_div,abs_div,abs_of_nonneg z0]
  rcases z0.eq_or_lt with h|h
  · rw [← h,div_zero]
    exact ep.le
  exact (div_le_iff₀ h).mpr approx

theorem marked_approximation_limit {f : ℕ → ℝ}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℝ) (c : ℝ),
      Tendsto g atTop (𝓝 c) ∧ ∀ᶠ n in atTop, |f n - g n| ≤ ε) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  suffices ∃ c : ℝ, ∀ _ : Unit, Tendsto f atTop (𝓝 c) by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,hc ()⟩
  apply common_approximation_limit (fun _ : Unit => f)
  intro ε ep
  obtain ⟨g,c,hg,close⟩ := approx (ε/2) (half_pos ep)
  refine ⟨c,fun _ => ?_⟩
  filter_upwards [close,Metric.tendsto_nhds.mp hg _ (half_pos ep)] with n near bound
  rw [Real.dist_eq] at bound
  exact (abs_sub_le _ _ _).trans ((add_le_add near bound.le).trans_eq (add_halves ε))

#print axioms marked_approximation_limit
end KiwiLean.R007.Gaussian
