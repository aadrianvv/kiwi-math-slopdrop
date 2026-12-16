import KiwiLean.R400.TraceSixCoverLift
import KiwiLean.R400.FixedCoverUnramified
import KiwiLean.R400.FixedOppositeAnalyticLift

/-!
# A comparison covering of the disk with two marked punctures

The comparison map is just an analytic function with the prescribed
orders and locations, topologically covering the plane minus 0 and 1
after removing its two marks. Nonvanishing derivative is derived from
that property. The analytic estimate and its equality statement follow
as soon as both maps use the same pair of marked λ endpoints.
-/

namespace KiwiLean.R400.FixedOppositeCover

open Set Metric Function
open LambdaCompactReduction ThetaLambdaCovering OppositePairContour
open OppositePairLocalMarking FixedOppositeRemovableLift FixedOppositeAnalyticLift
open TraceSixCoverLift FixedCoverUnramified

noncomputable section

/-- The order conditions are at the actual points and the fibre bounds
hold on the full open unit disk. No covering or univalence is required. -/
structure Pair (a : ℝ) (f : ℂ → ℂ) : Prop where
  positive : 0 < a
  inside : a < 1
  analytic : AnalyticOnNhd ℂ f unitDisk
  zero_only : ∀ z ∈ unitDisk, f z = 0 → z = -(a : ℂ)
  one_only : ∀ z ∈ unitDisk, f z = 1 → z = (a : ℂ)
  left_order : analyticOrderAt f (-(a : ℂ)) = ↑(2 : ℕ)
  right_order : analyticOrderAt (fun z => f z - 1) (a : ℂ) = ↑(1 : ℕ)

namespace Pair

variable {a : ℝ} {f : ℂ → ℂ} (p : Pair a f)
include p

theorem at_zero : f (-(a : ℂ)) = 0 :=
  apply_eq_zero_of_analyticOrderAt_ne_zero (by rw [p.left_order]; norm_num)

theorem at_one : f (a : ℂ) = 1 := sub_eq_zero.mp
  (apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun z => f z - 1)
    (by rw [p.right_order]; norm_num))

theorem left_inside : -(a : ℂ) ∈ unitDisk := by
  rw [mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.positive]
  exact p.inside

theorem right_inside : (a : ℂ) ∈ unitDisk := by
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.positive]
  exact p.inside

omit p in
private theorem mem {z : ℂ} (hz : ‖z‖ < 1) : z ∈ unitDisk := by
  rwa [mem_ball, dist_zero_right]

/-- Restrict the very same analytic map to the actual punctured disk. -/
def restrict : C(Source a, PuncturedPlane) :=
  puncturedSourceMap f (p.analytic.continuousOn.mono (fun _ hz => mem hz))
    (fun z hz => p.zero_only z (mem hz)) (fun z hz => p.one_only z (mem hz))

theorem read (z : Source a) : (p.restrict z : ℂ) = f z := rfl

theorem unramified (cover : IsCoveringMap p.restrict) :
    ∀ z ∈ puncturedOpposite a, deriv f z ≠ 0 := by
  let src : Set ℂ := {z | ‖z‖ < 1 ∧ z ≠ -(a : ℂ) ∧ z ≠ (a : ℂ)}
  have opened : IsOpen src := by
    have same : src = puncturedOpposite a := Set.ext fun _ => mem_puncturedOpposite.symm
    rw [same]
    exact isOpen_puncturedOpposite a
  have restrictHomeo : IsLocalHomeomorph (f ∘ (Subtype.val : Source a → ℂ)) :=
    punctured_open.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp cover.isLocalHomeomorph
  have lift : IsLocalHomeomorphOn f ((Subtype.val : Source a → ℂ) '' univ) :=
    restrictHomeo.isLocalHomeomorphOn.of_comp_right
      opened.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
  intro z hz
  exact deriv_ne_zero_of_local_homeomorph lift ⟨⟨z, mem_puncturedOpposite.mp hz⟩,
    mem_univ _, rfl⟩ (p.analytic z (puncturedOpposite_subset_unit a hz))

end Pair

/-- Change from the topological source type to the equivalent
ambient-set formulation used by the removable singularity argument. -/
private def actualLift {a μ : ℝ} (G : C(Source a, Source μ)) :
    C(↥(puncturedOpposite a), ↥(puncturedOpposite μ)) := by
  let fromAmbient : C(↥(puncturedOpposite a), Source a) :=
    ⟨fun z => ⟨z, mem_puncturedOpposite.mp z.2⟩, continuous_subtype_val.subtype_mk _⟩
  let toAmbient : C(Source μ, ↥(puncturedOpposite μ)) :=
    ⟨fun z => ⟨z, mem_puncturedOpposite.mpr z.2⟩, continuous_subtype_val.subtype_mk _⟩
  exact toAmbient.comp (G.comp fromAmbient)

/-- The hypotheses here contain no assumed analytic lift or closed
lobe through the comparison covering. -/
theorem comparison_of_common_sheets {a μ : ℝ} {f h : ℂ → ℂ}
    (p : Pair a f) (q : Pair μ h) (cover : IsCoveringMap q.restrict)
    {fit : 2*a < 1} {fits : 2*μ < 1} {u v : Word}
    (candidate : HasSheet p.positive fit p.restrict u v)
    (comparison : HasSheet q.positive fits q.restrict u v) :
    μ ≤ a ∧ (μ = a → EqOn f h unitDisk) := by
  obtain ⟨G, lifts⟩ := lift_of_common_sheets candidate comparison cover
  apply comparison_and_rigidity_of_continuous_lift p.positive p.inside q.positive.le
    p.analytic q.analytic (q.unramified cover) p.at_zero p.at_one q.zero_only q.one_only (actualLift G)
  intro z
  exact congrArg Subtype.val (congrFun lifts ⟨z, mem_puncturedOpposite.mp z.2⟩)

end
end KiwiLean.R400.FixedOppositeCover
