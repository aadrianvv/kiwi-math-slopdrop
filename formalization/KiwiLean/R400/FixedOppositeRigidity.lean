import KiwiLean.R400.FixedOppositeCover
import KiwiLean.R400.TraceSixCommonSheet
import KiwiLean.R400.GlobalWordReductionFromAnnulus

/-!
# Sharp comparison for a normalized pair against any small covering pair

For the points −a and a of orders (2,1), respectively, there is no
trace hypothesis to assume. A genuine annular trace estimate at radius
a rules out every extraneous relative basing of the two lobe marks.
Apply this to each pair, lift through the second pair's topological
covering, remove the punctures and use the two-point Schwarz equality
case. The comparison covering itself is an input, not a conclusion.
-/

namespace KiwiLean.R400.FixedOppositeCover

open Set Metric Function
open BEAnnulus LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open OppositePairContour OppositePairLocalMarking FixedOppositeRemovableLift
open TraceSixBasedGenerators TraceSixCommonSheet TraceSixCoverLift
open scoped MatrixGroups

noncomputable section

namespace Pair

variable {a : ℝ} {f : ℂ → ℂ} (p : Pair a f)
include p

private theorem omit_marks : ∀ z ∈ unitAnnulus a, f z ≠ 0 ∧ f z ≠ 1 := by
  intro z hz
  have inside : z ∈ unitDisk := by rw [mem_ball, dist_zero_right]; exact hz.2
  have far := hz.1
  constructor
  · intro h
    rw [p.zero_only z inside h, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos p.positive] at far
    exact lt_irrefl _ far
  · intro h
    rw [p.one_only z inside h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.positive] at far
    exact lt_irrefl _ far

/-- This is the annular bound for *every* free word marking of this
particular outer image, even a non-reduced representative. -/
theorem short_outer (small : a ≤ 1 / 39)
    (outside : a < Real.sqrt a) (hr : Real.sqrt a < 1)
    {y : ℝ} {hy : 1 ≤ y} (w : Word)
    (H : ClosedLoopHomotopy (wordLoop y hy w)
      ((positiveOuterLoop p.positive outside hr).map p.restrict.continuous)) :
    (wordMatrix w).trace.natAbs < 18 := by
  by_cases hyperbolic : 2 < (wordMatrix w).trace.natAbs
  · have analytic : AnalyticOnNhd ℂ f (unitAnnulus a) := by
      apply p.analytic.mono
      intro z hz
      rw [mem_ball, dist_zero_right]
      exact hz.2
    apply traceMagnitude_lt_eighteen_of_annular_estimate small
    apply traceBEAnnularRadius_le_of_annulus_free_marking p.positive p.inside w hyperbolic
      f analytic p.omit_marks y hy H.toContinuousMap H.apply_zero _ H.prop
    intro t
    apply (H.apply_one t).trans
    apply Subtype.ext
    change (p.restrict (positiveOuterLoop p.positive outside hr t) : ℂ) = _
    rw [p.read, positiveOuterLoop_read,
      annulus_center_image_loop p.positive p.inside f analytic p.omit_marks]
  · omega

/-- A common sheet is forced by the analytic orders and radius alone;
no input word, trace, connector, height or sheet is chosen for the pair. -/
theorem canonical_sheet (small : a ≤ 1 / 39) (fit : 2*a < 1) :
    HasSheet p.positive fit p.restrict [.A, .A] [.B] := by
  have outside : a < Real.sqrt a := (Real.lt_sqrt p.positive.le).mpr
    (by nlinarith [mul_pos p.positive (sub_pos.mpr p.inside)])
  have hr : Real.sqrt a < 1 := (Real.sqrt_lt p.positive.le zero_le_one).mpr
    (by simpa only [one_pow] using p.inside)
  obtain ⟨y, hy, ctl⟩ := LambdaCuspHomotopy.exists_controlled_height
  obtain ⟨⟨outer⟩, ⟨left⟩, ⟨right⟩⟩ :=
    actual_outer_and_marked_lobes p.positive outside hr fit p.restrict p.read
      (p.analytic _ p.left_inside) (p.analytic _ p.right_inside) (m := 2) (n := 1)
      (by decide) (by decide) p.left_order p.right_order y hy ctl
  obtain ⟨τ, hL, hR⟩ := common_sheet_of_short_lobes _ _ left right
    (fun w h => p.short_outer small outside hr w (h.some.trans outer.symm))
  have double : wordSL [.A, .A] = A^2 := by rw [wordSL_cons, wordSL_cons, wordSL_nil, mul_one, pow_two]
  have single : wordSL [.B] = B := by rw [wordSL_cons, wordSL_nil, mul_one]
  exact ⟨τ, by rwa [double], by rwa [single]⟩

end Pair

/-- Sharp normalized comparison with no trace, monodromy, unramified
or lift hypothesis. Only the comparison pair has to be a covering.
The candidate radius need not itself be small. -/
theorem comparison_and_rigidity {a μ : ℝ} {f h : ℂ → ℂ}
    (p : Pair a f) (q : Pair μ h)
    (small : μ ≤ 1 / 39) (cover : IsCoveringMap q.restrict) :
    μ ≤ a ∧ (μ = a → EqOn f h unitDisk) := by
  by_cases h : a ≤ 1 / 39
  · exact comparison_of_common_sheets p q cover (p.canonical_sheet h (by linarith))
      (q.canonical_sheet small (by linarith))
  · have strict := lt_of_le_of_lt small (lt_of_not_ge h)
    exact ⟨strict.le, fun eq => (strict.ne eq).elim⟩

/-- In particular, two such analytic comparison covers are identical
in these normalized source coordinates, including the parameter. -/
theorem unique_normalized_cover {a μ : ℝ} {f h : ℂ → ℂ}
    (p : Pair a f) (q : Pair μ h)
    (smallA : a ≤ 1 / 39) (smallM : μ ≤ 1 / 39)
    (coverA : IsCoveringMap p.restrict) (coverM : IsCoveringMap q.restrict) :
    a = μ ∧ EqOn f h unitDisk := by
  obtain ⟨lower, sharp⟩ := comparison_and_rigidity p q smallM coverM
  have upper := (comparison_and_rigidity q p smallA coverA).1
  exact ⟨le_antisymm upper lower, sharp (le_antisymm lower upper)⟩

end
end KiwiLean.R400.FixedOppositeCover
