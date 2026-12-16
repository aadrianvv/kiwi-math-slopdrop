import KiwiLean.R400.MarkedWordWinding
import KiwiLean.R400.CyclicWordFreeReduction
import KiwiLean.R400.GoldbergConnectedTraceTen
import KiwiLean.R400.GoldbergOrientedMarking
import KiwiLean.R400.MeromorphicNodalFactorization

/-!
# R400: actual winding counts and an actual marking of the original f

Factor the zeros on the analytic disk, including their exact analytic
multiplicities, and take a closing logarithm of the nonvanishing unit.
Each factor z − a contributes one turn on a circle outside |a|.
Apply the same computation to 1 − f and compare with the two proved
marked-word windings along a genuine free homotopy.
-/

set_option autoImplicit false

open scoped Topology

namespace KiwiLean.R400.GoldbergActualMarking

open Set Filter Metric unitInterval
open LambdaCompactReduction LambdaMarkedLoops LambdaWordMonodromy
open LoopLogIncrement MarkedWordWinding CyclicWordFreeReduction
open GoldbergPullback GoldbergMarkedFactorization GoldbergConnectedTraceTen GoldbergMarkingOrientation
noncomputable section

/-- Actual analytic factorization on an open disk, assigning zero
multiplicity to any extra supplied finite marks. -/
theorem disc_log_unit_factorization {f : ℂ → ℂ} {outer : ℝ}
    (analytic : AnalyticOnNhd ℂ f (ball 0 outer))
    (nonzeroSomewhere : ∃ u ∈ ball (0 : ℂ) outer, f u ≠ 0)
    (marks : Finset ℂ) (marksIn : ∀ a ∈ marks, a ∈ ball (0 : ℂ) outer)
    (captures : ∀ a ∈ ball (0 : ℂ) outer, f a = 0 → a ∈ marks) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball 0 outer) ∧
      ∀ z ∈ ball (0 : ℂ) outer,
        f z = Complex.exp (L z) * ∏ a ∈ marks, (z - a) ^ goldbergZeroMultiplicity f a := by
  classical
  let U := ball (0 : ℂ) outer
  let D := MeromorphicOn.divisor f U
  obtain ⟨anchor, anchorIn, anchorNonzero⟩ := nonzeroSomewhere
  have anchorOrder : analyticOrderAt f anchor = 0 :=
    (analytic anchor anchorIn).analyticOrderAt_eq_zero.mpr anchorNonzero
  have analyticFinite (a : ℂ) (inU : a ∈ U) : analyticOrderAt f a ≠ ⊤ :=
    analytic.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) outer).isPreconnected
      anchorIn inU (by rw [anchorOrder]; simp)
  have finite (a : U) : meromorphicOrderAt f a ≠ ⊤ := by
    obtain ⟨order, equal⟩ := ENat.ne_top_iff_exists.mp (analyticFinite a a.2)
    rw [(analytic a a.2).meromorphicOrderAt_eq, ← equal, ENat.map_natCast]
    exact WithTop.coe_ne_top
  have divisorNat (a : ℂ) (inU : a ∈ U) : D a = (analyticOrderNatAt f a : ℤ) := by
    obtain ⟨order, equal⟩ := ENat.ne_top_iff_exists.mp (analyticFinite a inU)
    dsimp only [D]
    rw [MeromorphicOn.divisor_apply analytic.meromorphicOn inU, (analytic a inU).meromorphicOrderAt_eq]
    simp [analyticOrderNatAt, ← equal]
  have support : D.support ⊆ (marks : Set ℂ) := by
    intro a inSupport
    have inU := D.supportWithinDomain inSupport
    by_contra outside
    have nonzero : f a ≠ 0 := fun zero => outside (captures a inU zero)
    have ordinaryOrder := (analytic a inU).analyticOrderAt_eq_zero.mpr nonzero
    exact inSupport (by simp [divisorNat a inU, analyticOrderNatAt, ordinaryOrder])
  have divisorMarks (a : ℂ) (marked : a ∈ marks) :
      D a = (goldbergZeroMultiplicity f a : ℤ) := by
    have inU := marksIn a marked
    rw [divisorNat a inU]
    by_cases atZero : f a = 0
    · simp [goldbergZeroMultiplicity, atZero]
    · have ordinaryOrder := (analytic a inU).analyticOrderAt_eq_zero.mpr atZero
      simp [goldbergZeroMultiplicity, atZero, analyticOrderNatAt, ordinaryOrder]
  obtain ⟨unit, unitAnalytic, unitNonzero, factor⟩ :=
    analytic.meromorphicOn.extract_zeros_poles finite (marks.finite_toSet.subset support)
  obtain ⟨L, logAnalytic, logEq⟩ := exists_analytic_log_on_convex_open isOpen_ball
    (convex_ball (0 : ℂ) outer) ⟨anchor, anchorIn⟩ unitAnalytic (fun z hz => unitNonzero ⟨z, hz⟩)
  have factorSupport : Function.mulSupport (fun a : ℂ => fun z : ℂ => (z - a) ^ D a) ⊆
      (marks : Set ℂ) := by
    intro a inSupport
    by_contra absent
    have Dzero : D a = 0 := by by_contra notZero; exact absent (support notZero)
    apply inSupport
    funext z
    simp [Dzero]
  have finiteProd (z : ℂ) :
      (∏ᶠ a : ℂ, (fun w : ℂ => (w - a) ^ D a)) z =
        ∏ a ∈ marks, (z - a) ^ goldbergZeroMultiplicity f a := by
    rw [finprod_eq_prod_of_mulSupport_subset _ factorSupport, Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro a marked
    rw [divisorMarks a marked, zpow_natCast]
  let P := fun z : ℂ => ∏ a ∈ marks, (z - a) ^ goldbergZeroMultiplicity f a
  have factorExp : f =ᶠ[codiscreteWithin U] fun z => Complex.exp (L z) * P z := by
    filter_upwards [factor, self_mem_codiscreteWithin U] with z eqAt inU
    change f z = ((∏ᶠ a : ℂ, (fun w : ℂ => (w - a) ^ D a)) z) * unit z at eqAt
    rw [eqAt, finiteProd]
    change P z * unit z = Complex.exp (L z) * P z
    have value : Complex.exp (L z) = unit z := logEq inU
    rw [value, mul_comm]
  have continuousP : Continuous P := by
    unfold P
    fun_prop
  refine ⟨L, logAnalytic, fun z inU => ?_⟩
  have near := punctured_eq_of_codiscrete_open isOpen_ball factorExp inU
  have rhsCont : ContinuousAt (fun w => Complex.exp (L w) * P w) z :=
    (Complex.continuous_exp.continuousAt.comp (logAnalytic z inU).continuousAt).mul continuousP.continuousAt
  exact tendsto_nhds_unique ((analytic z inU).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((rhsCont.tendsto.mono_left nhdsWithin_le_nhds).congr' near.symm)

/-- One positive turn on the radius-R circle, centered at zero. -/
def positiveRadiusCircle (R : ℝ) (u : I) : ℂ := (R : ℂ) * positiveTurn u

private theorem positiveRadiusCircle_continuous (R : ℝ) : Continuous (positiveRadiusCircle R) :=
  continuous_const.mul positiveTurn_continuous

theorem positiveRadiusCircle_norm {R : ℝ} (Rnonnegative : 0 ≤ R) (u : I) :
    ‖positiveRadiusCircle R u‖ = R := by
  rw [positiveRadiusCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Rnonnegative,
    positiveTurn_norm, mul_one]

private theorem positiveRadiusCircle_closed (R : ℝ) : positiveRadiusCircle R 1 = positiveRadiusCircle R 0 := by
  rw [positiveRadiusCircle, positiveRadiusCircle, positiveTurn_one, positiveTurn_zero]

/-- The individual factor consisting of a single zero inside the
circle has one exact turn. Its residual 1 − a/z has a closing
principal log because the circle encloses a strictly. -/
theorem circle_minus_interior_point_has_turn {R : ℝ} (Rpos : 0 < R) {a : ℂ} (inside : ‖a‖ < R) :
    HasLogIncrement (fun u => positiveRadiusCircle R u - a) 1 := by
  let c := positiveRadiusCircle R
  have cNe (u : I) : c u ≠ 0 := by
    apply norm_pos_iff.mp
    simpa only [c, positiveRadiusCircle_norm Rpos.le] using Rpos
  let residual : C(I, ℂ) := ⟨fun u => 1 - a / c u,
    continuous_const.sub (continuous_const.div (positiveRadiusCircle_continuous R) cNe)⟩
  have residualClosed : residual 1 = residual 0 :=
    congrArg (fun z : ℂ => 1 - a / z) (positiveRadiusCircle_closed R)
  have residualPositive (u : I) : 0 < (residual u).re := by
    have ratio : ‖a / c u‖ < 1 := by
      rw [norm_div, show ‖c u‖ = R from positiveRadiusCircle_norm Rpos.le u]
      exact (div_lt_one Rpos).mpr inside
    change 0 < (1 - a / c u).re
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (a / c u)]
  have residualCount : HasLogIncrement (fun u => 1 - a / c u) 0 :=
    logIncrement_zero_of_re_pos residual residualClosed residualPositive
  have cCount : HasLogIncrement c 1 := by
    change HasLogIncrement (fun u => (R : ℂ) * positiveTurn u) 1
    simpa only [zero_add] using logIncrement_mul
      (logIncrement_constant (z := (R : ℂ)) (Complex.ofReal_ne_zero.mpr Rpos.ne')) positiveTurn_logIncrement
  have product : HasLogIncrement (fun u => c u * (1 - a / c u)) 1 := by
    simpa only [add_zero] using logIncrement_mul cCount residualCount
  apply hasLogIncrement_congr product
  intro u
  change c u * (1 - a / c u) = c u - a
  field_simp [cNe u]

/-- Exact argument-principle count of the zeros inside a circle, via
actual analytic factorization and continuous logarithms. -/
theorem analytic_circle_zero_logIncrement {f : ℂ → ℂ} {R outer : ℝ}
    (Rpos : 0 < R) (inner : R < outer)
    (analytic : AnalyticOnNhd ℂ f (ball 0 outer))
    (marks : Finset ℂ) (marksInside : ∀ a ∈ marks, ‖a‖ < R)
    (captures : ∀ a ∈ ball (0 : ℂ) outer, f a = 0 → a ∈ marks) :
    HasLogIncrement (fun u => f (positiveRadiusCircle R u))
      ((∑ a ∈ marks, goldbergZeroMultiplicity f a : ℕ) : ℤ) := by
  let c := positiveRadiusCircle R
  have circleIn (u : I) : c u ∈ ball (0 : ℂ) outer := by
    rw [Metric.mem_ball, dist_zero_right, positiveRadiusCircle_norm Rpos.le]
    exact inner
  have nonzero : f (c 0) ≠ 0 := by
    intro zero
    have bad := marksInside _ (captures _ (circleIn 0) zero)
    rw [positiveRadiusCircle_norm Rpos.le] at bad
    exact lt_irrefl _ bad
  have marksIn (a : ℂ) (mem : a ∈ marks) : a ∈ ball (0 : ℂ) outer := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (marksInside a mem).trans inner
  obtain ⟨L, Lanalytic, factor⟩ :=
    disc_log_unit_factorization analytic ⟨c 0, circleIn 0, nonzero⟩ marks marksIn captures
  have circleCont : Continuous c := positiveRadiusCircle_continuous R
  have logCont : Continuous (fun u => L (c u)) := continuous_iff_continuousAt.mpr fun u =>
    (Lanalytic _ (circleIn u)).continuousAt.comp circleCont.continuousAt
  have unitCount : HasLogIncrement (fun u => Complex.exp (L (c u))) 0 := by
    refine ⟨⟨fun u => L (c u), logCont⟩, fun _ => rfl, ?_⟩
    change L (positiveRadiusCircle R 1) = L (positiveRadiusCircle R 0) + turn 0
    rw [positiveRadiusCircle_closed R, turn_zero, add_zero]
  have atMark (a : ℂ) (marked : a ∈ marks) :
      HasLogIncrement (fun u => (c u - a) ^ goldbergZeroMultiplicity f a)
        (goldbergZeroMultiplicity f a : ℤ) := by
    simpa only [zpow_natCast, mul_one] using
      logIncrement_zpow (circle_minus_interior_point_has_turn Rpos (marksInside a marked))
        (goldbergZeroMultiplicity f a : ℤ)
  have productCount := logIncrement_finset_prod marks
    (fun a u => (c u - a) ^ goldbergZeroMultiplicity f a)
    (fun a => (goldbergZeroMultiplicity f a : ℤ)) atMark
  have together :
      HasLogIncrement (fun u => Complex.exp (L (c u)) * ∏ a ∈ marks, (c u - a) ^ goldbergZeroMultiplicity f a)
        ((∑ a ∈ marks, goldbergZeroMultiplicity f a : ℕ) : ℤ) := by
    simpa only [Nat.cast_sum, zero_add] using logIncrement_mul unitCount productCount
  exact hasLogIncrement_congr together (fun u => (factor (c u) (circleIn u)).symm)

/-- The original chosen loop of f is precisely its value on the
positive traversal of the circle of radius √39. -/
theorem originalImageLoop_eq_positiveRadiusCircle (f : ℂ → ℂ)
    (analytic : AnalyticOnNhd ℂ f (ball 0 39)) (omits : OmitsOnAnnulus f) (u : I) :
    (originalImageLoop f analytic omits u : ℂ) =
      f (positiveRadiusCircle goldbergCenterRadius u) := by
  change f (zCoordinate (originalVertical originalBase u)) = _
  have base : zCoordinate originalBase = (goldbergCenterRadius : ℂ) := by
    change (Real.sqrt 39 : ℂ) * Complex.exp 0 = _
    rw [Complex.exp_zero, mul_one]
    rfl
  rw [originalVertical_zCoordinate, base]
  rfl

/-- Both puncture windings of the original actual image loop are the
exact zero and one analytic multiplicities, counted with the same
finite marked set as the checked Goldberg trace-ten theorem. -/
theorem originalImageLoop_exact_logCounts (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39))
    (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1) :
    PuncturedLogCounts (originalImageLoop f analytic (omits_of_exact_unit_marks f marks marksExactly unitMarks))
      ((∑ a ∈ marks, goldbergZeroMultiplicity f a : ℕ) : ℤ)
      ((∑ a ∈ marks, goldbergOneMultiplicity f a : ℕ) : ℤ) := by
  let R := goldbergCenterRadius
  have aboveOne : 1 < R := goldbergCenterRadius_above_one
  have positiveR : 0 < R := zero_lt_one.trans aboveOne
  have outerR : R < 39 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 39)).mpr (by norm_num)
  have strictMarks (a : ℂ) (ma : a ∈ marks) : ‖a‖ < R := (unitMarks a ma).trans_lt aboveOne
  have capturesZero (a : ℂ) (inDisk : a ∈ ball (0 : ℂ) 39) (zero : f a = 0) :=
    (marksExactly a).mpr ⟨inDisk, Or.inl zero⟩
  have zeroCount := analytic_circle_zero_logIncrement positiveR outerR analytic marks strictMarks capturesZero
  let g := orientedFunction true f
  have analyticG : AnalyticOnNhd ℂ g (ball (0 : ℂ) 39) := orientedFunction_analytic true analytic
  have marksG := orientedFunction_exact_marks true marksExactly
  have capturesOne (a : ℂ) (inDisk : a ∈ ball (0 : ℂ) 39) (zero : g a = 0) :=
    (marksG a).mpr ⟨inDisk, Or.inl zero⟩
  have oneCount := analytic_circle_zero_logIncrement positiveR outerR analyticG marks strictMarks capturesOne
  constructor
  · exact hasLogIncrement_congr zeroCount (fun u => (originalImageLoop_eq_positiveRadiusCircle f analytic _ u).symm)
  · have rightSum : (∑ a ∈ marks, goldbergZeroMultiplicity g a) =
        ∑ a ∈ marks, goldbergOneMultiplicity f a := by
      apply Finset.sum_congr rfl
      intro a _
      exact orientedFunction_zeroMultiplicity true f a
    rw [rightSum] at oneCount
    exact hasLogIncrement_congr oneCount
      (fun u => congrArg (fun z : ℂ => 1 - z) (originalImageLoop_eq_positiveRadiusCircle f analytic _ u).symm)

/-- The final marking handoff: a genuine reduced word for the original
scaled holomorphic function, with both signed exponent sums proved to
equal the original marked analytic multiplicities. -/
theorem original_has_reduced_marking_with_exact_counts
    (f : ℂ → ℂ) (analytic : AnalyticOnNhd ℂ f (ball 0 39))
    (marks : Finset ℂ)
    (marksExactly : ∀ a, a ∈ marks ↔ a ∈ ball (0 : ℂ) 39 ∧ (f a = 0 ∨ f a = 1))
    (unitMarks : ∀ a ∈ marks, ‖a‖ ≤ 1) :
    ∃ y : ℝ, ∃ hy : 1 ≤ y, ∃ word : Word, CyclicallyReduced word ∧
      exponentA word = ((∑ a ∈ marks, goldbergZeroMultiplicity f a : ℕ) : ℤ) ∧
      exponentB word = ((∑ a ∈ marks, goldbergOneMultiplicity f a : ℕ) : ℤ) ∧
      Nonempty (ClosedLoopHomotopy (wordLoop y hy word)
        (originalImageLoop f analytic (omits_of_exact_unit_marks f marks marksExactly unitMarks))) := by
  let γ := originalImageLoop f analytic (omits_of_exact_unit_marks f marks marksExactly unitMarks)
  obtain ⟨y, hy, wordCounts⟩ := exists_marked_cusp_basing_for_exact_winding
  obtain ⟨word, reduced, ⟨marking⟩⟩ := punctured_loop_has_cyclically_reduced_marking γ y hy
  have winding := puncturedLogCounts_of_free_homotopy marking (wordCounts word)
  have counts := originalImageLoop_exact_logCounts f analytic marks marksExactly unitMarks
  exact ⟨y, hy, word, reduced, hasLogIncrement_unique winding.1 counts.1,
    hasLogIncrement_unique winding.2 counts.2, ⟨marking⟩⟩

end

end KiwiLean.R400.GoldbergActualMarking
