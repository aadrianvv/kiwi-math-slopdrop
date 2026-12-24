module

public import KiwiLean.R400.FixedOppositeRemovableLift
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-!
# The continuous covering lift is analytic where the cover is unramified

A true continuous lift on the open twice-punctured source picks out
one analytic local inverse of the comparison function. No analytic
branch of the topologically constructed lift is supplied here.
-/

namespace KiwiLean.R400.FixedOppositeAnalyticLift

open Complex Metric Set Filter Function
open scoped Topology
open FixedOppositeRemovableLift

theorem isOpen_puncturedOpposite (a : ℝ) : IsOpen (puncturedOpposite a) :=
  (isOpen_ball.sdiff isClosed_singleton).sdiff isClosed_singleton

theorem puncturedOpposite_subset_unit (a : ℝ) : puncturedOpposite a ⊆ unitDisk :=
  sdiff_subset.trans sdiff_subset

/-- Near each point a continuous lift through a noncritical point of h
agrees with the analytic inverse of h composed with f. -/
theorem analyticOnNhd_of_continuous_lift {s : Set ℂ} {f h lift : ℂ → ℂ}
    (openS : IsOpen s) (fAnalytic : AnalyticOnNhd ℂ f s)
    (hAnalytic : ∀ z ∈ s, AnalyticAt ℂ h (lift z))
    (unramified : ∀ z ∈ s, deriv h (lift z) ≠ 0)
    (liftContinuous : ContinuousOn lift s)
    (liftEquation : EqOn (h ∘ lift) f s) :
    AnalyticOnNhd ℂ lift s := by
  intro z hz
  let ha := hAnalytic z hz
  let nz := unramified z hz
  let r := ha.hasStrictDerivAt.localInverse _ _ _ nz
  have rAnalytic : AnalyticAt ℂ r (f z) := by
    rw [← liftEquation hz]
    exact ha.analyticAt_localInverse nz
  have atZ : ContinuousAt lift z :=
    liftContinuous.continuousAt (openS.mem_nhds hz)
  have leftInv : ∀ᶠ w in 𝓝 (lift z), r (h w) = w :=
    HasStrictDerivAt.eventually_left_inverse ..
  apply (rAnalytic.comp (fAnalytic z hz)).congr
  filter_upwards [atZ.tendsto.eventually leftInv, openS.mem_nhds hz] with w hw hp
  change r (f w) = lift w
  rw [← liftEquation hp]
  exact hw

/-- A continuous lift on the actual punctured subtype suffices directly
for the centered estimate and the equality classification. -/
theorem comparison_and_rigidity_of_continuous_lift
    {a μ : ℝ} {f h : ℂ → ℂ}
    (a0 : 0 < a) (a1 : a < 1) (μ0 : 0 ≤ μ)
    (fAnalytic : AnalyticOnNhd ℂ f unitDisk)
    (hAnalytic : AnalyticOnNhd ℂ h unitDisk)
    (hUnramified : ∀ z ∈ puncturedOpposite μ, deriv h z ≠ 0)
    (zero : f (-(a : ℂ)) = 0) (one : f (a : ℂ) = 1)
    (hZero : ∀ z ∈ unitDisk, h z = 0 → z = -(μ : ℂ))
    (hOne : ∀ z ∈ unitDisk, h z = 1 → z = (μ : ℂ))
    (L : C(↥(puncturedOpposite a), ↥(puncturedOpposite μ)))
    (commutes : ∀ z, h (L z : ℂ) = f z) :
    μ ≤ a ∧ (μ = a → EqOn f h unitDisk) := by
  classical
  let lift (z : ℂ) : ℂ := if hz : z ∈ puncturedOpposite a then (L ⟨z,hz⟩ : ℂ) else 0
  have same {z : ℂ} (hz : z ∈ puncturedOpposite a) : lift z = (L ⟨z,hz⟩ : ℂ) := dite_eq_left hz
  have maps : MapsTo lift (puncturedOpposite a) (puncturedOpposite μ) := by
    intro z hz
    rw [same hz]
    exact (L ⟨z,hz⟩).property
  have liftEq : EqOn (h ∘ lift) f (puncturedOpposite a) := by
    intro z hz
    change h (lift z) = f z
    rw [same hz]
    exact commutes ⟨z,hz⟩
  have cont : ContinuousOn lift (puncturedOpposite a) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr (fun z => (same z.property).symm)
  have diff := (analyticOnNhd_of_continuous_lift (isOpen_puncturedOpposite a)
    (fAnalytic.mono (puncturedOpposite_subset_unit a))
    (fun z hz => hAnalytic _ (puncturedOpposite_subset_unit μ (maps hz)))
    (fun z hz => hUnramified _ (maps hz)) cont liftEq).differentiableOn
  exact comparison_and_rigidity_of_lift a0 a1 μ0 fAnalytic.continuousOn hAnalytic.continuousOn
    zero one hZero hOne diff (maps.mono_right (puncturedOpposite_subset_unit μ)) liftEq

end KiwiLean.R400.FixedOppositeAnalyticLift
