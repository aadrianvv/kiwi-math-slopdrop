module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The centered Schwarz comparison for two opposite marked points

For a disk map sending ±a to ±μ with the same signs, take its odd part.
Schwarz gives μ ≤ a, and in equality that odd part is the identity.
The parallelogram identity then bounds the even part by √(1 − |z|²);
maximum modulus on interior circles forces it to vanish.
-/

namespace KiwiLean.R400.FixedOppositeSchwarz

open Complex Metric Set

private theorem real_mem_unit {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    (r : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r0]
  exact r1

/-- An analytic unit disk map preserving the order of opposite real marks
can only bring them closer. In the equality case the entire map is the identity. -/
theorem le_and_eqOn_id_of_opposite_marks {ψ : ℂ → ℂ} {a μ : ℝ}
    (a0 : 0 < a) (a1 : a < 1) (μ0 : 0 ≤ μ)
    (analytic : DifferentiableOn ℂ ψ (ball 0 1))
    (bounded : MapsTo ψ (ball 0 1) (closedBall 0 1))
    (negative : ψ (-(a : ℂ)) = -(μ : ℂ)) (positive : ψ (a : ℂ) = (μ : ℂ)) :
    μ ≤ a ∧ (μ = a → EqOn ψ id (ball 0 1)) := by
  let odd : ℂ → ℂ := fun z => (ψ z - ψ (-z)) / 2
  let even : ℂ → ℂ := fun z => (ψ z + ψ (-z)) / 2
  have negBall : MapsTo (fun z : ℂ => -z) (ball 0 1) (ball 0 1) := by
    intro z hz
    simpa only [mem_ball_zero_iff, norm_neg] using hz
  have normBound {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖ψ z‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (bounded hz)
  have reflected : DifferentiableOn ℂ (fun z => ψ (-z)) (ball 0 1) :=
    analytic.comp differentiable_id.neg.differentiableOn negBall
  have oddDiff : DifferentiableOn ℂ odd (ball 0 1) :=
    (analytic.sub reflected).div_const 2
  have evenDiff : DifferentiableOn ℂ even (ball 0 1) :=
    (analytic.add reflected).div_const 2
  have oddZero : odd 0 = 0 := by simp [odd]
  have oddAtA : odd (a : ℂ) = (μ : ℂ) := by
    dsimp only [odd]
    rw [negative, positive]
    ring
  have normTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  have oddBound : MapsTo odd (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, show odd z = (ψ z - ψ (-z)) / 2 from rfl,
      norm_div, normTwo]
    apply (div_le_one (by norm_num)).2
    linarith [norm_sub_le (ψ z) (ψ (-z)), normBound hz, normBound (negBall hz)]
  have ha := real_mem_unit a0.le a1
  have schwarz := Complex.norm_le_norm_of_mapsTo_ball oddDiff oddBound oddZero (mem_ball_zero_iff.mp ha)
  rw [oddAtA, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg μ0,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos a0] at schwarz
  refine ⟨schwarz, fun eq => ?_⟩
  have slope : dslope odd 0 (a : ℂ) = 1 := by
    have anz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a0.ne'
    rw [dslope_of_ne _ anz, slope_def_field, oddAtA, oddZero, eq]
    simp [anz]
  have oddId : EqOn odd id (ball (0 : ℂ) 1) := by
    have aff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div oddDiff
      (by rwa [oddZero]) ha (by rw [slope, norm_one, div_one])
    intro z hz
    change odd z = z
    simpa only [oddZero, slope, sub_zero, smul_eq_mul, mul_one, zero_add] using aff hz
  have evenSquare {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖even z‖ ^ 2 ≤ 1 - ‖z‖ ^ 2 := by
    have identity := parallelogram_law_with_norm ℝ (ψ z) (ψ (-z))
    have x := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (normBound hz)
    have y := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 (normBound (negBall hz))
    have oddAt : odd z = z := oddId hz
    have no : ‖ψ z - ψ (-z)‖ = 2 * ‖z‖ := by
      have oe := congrArg norm oddAt
      change ‖(ψ z - ψ (-z)) / 2‖ = ‖z‖ at oe
      rwa [norm_div, normTwo, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at oe
    have ne : ‖ψ z + ψ (-z)‖ = 2 * ‖even z‖ := by
      have ee : ‖even z‖ = ‖ψ z + ψ (-z)‖ / 2 := by
        change ‖(ψ z + ψ (-z)) / 2‖ = _
        rw [norm_div, normTwo]
      linarith [ee]
    rw [no, ne] at identity
    nlinarith
  intro z hz
  have hz1 := mem_ball_zero_iff.mp hz
  have evenZero : even z = 0 := by
    by_contra hn
    let C := ‖even z‖ ^ 2
    have Cpos : 0 < C := pow_pos (norm_pos_iff.mpr hn) _
    let r := max ((1 + ‖z‖) / 2) (1 - C / 4)
    have zr : ‖z‖ < r := (by linarith only [hz1] : ‖z‖ < (1 + ‖z‖) / 2).trans_le (le_max_left _ _)
    have r1 : r < 1 := max_lt (by linarith only [hz1]) (by linarith only [Cpos])
    have r0 : 0 ≤ r := (norm_nonneg z).trans zr.le
    have rBound : 1 - C / 4 ≤ r := le_max_right _ _
    have radNonneg : 0 ≤ 1 - r ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr r1.le) (show 0 ≤ 1 + r by linarith)]
    have maxBound : ‖even z‖ ≤ Real.sqrt (1 - r ^ 2) := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (evenDiff.diffContOnCl_ball (closedBall_subset_ball r1)) ?_
        (subset_closure (mem_ball_zero_iff.mpr zr))
      intro w hw
      have ws := frontier_ball_subset_sphere hw
      have wn : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using ws
      have w1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (wn.trans_lt r1)
      have bound := evenSquare w1
      rw [wn] at bound
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
        (by rw [Real.sq_sqrt radNonneg]; exact bound)
    have Csmall : C ≤ 1 - r ^ 2 := by
      have b := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 maxBound
      rwa [Real.sq_sqrt radNonneg] at b
    have rsmall := mul_le_mul_of_nonneg_left (show 1 + r ≤ 2 by linarith only [r1])
      (sub_nonneg.mpr r1.le)
    nlinarith only [rsmall, Csmall, Cpos, rBound]
  have sum : ψ z = odd z + even z := by dsimp only [odd, even]; ring
  rw [sum, evenZero, add_zero]
  exact oddId hz

end KiwiLean.R400.FixedOppositeSchwarz
