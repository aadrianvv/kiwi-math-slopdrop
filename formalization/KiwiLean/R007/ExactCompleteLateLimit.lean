import KiwiLean.R007.ExactLateKernelMargin
import KiwiLean.R007.ExactDyadicPinnedBracket
import KiwiLean.R007.ExactTrueGridUniformFloor

/-! Local limit with both exact lattice charges and every comparison cut.
The side lengths and both triples of low marks may move along an arbitrary
cofinal subsequence. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal Topology RealInnerProductSpace

theorem quarter_pos : (0 : ℝ) < 1 / 4 := by norm_num
theorem quarter_lt_b : (1 / 4 : ℝ) < b := by unfold b; linarith only [log_two_gt_d9]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {size : ℕ → ℕ}

theorem moving_dyadic_limit (S : SharedIncoming (1/4) size) (sc : Tendsto size atTop atTop)
    (J : FourWing (1/4) b →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ v, HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊ ^ 2)) P) (m : ℕ) (r : ℝ) :
    Tendsto (fun k => movingMeshCash S (2 ^ m) k r) atTop
      (𝓝 (finiteLateKernel quarter_pos quarter_lt_b J S.arrival m r)) := by
  let t := uniformKnot (1/4) b (2 ^ m)
  let T := Bool × Option (Fin (2 ^ m + 1))
  let lab : Fin (Fintype.card T) → T := (Fintype.equivFin T).symm
  have : Nonempty (Fin (Fintype.card T)) := ⟨Fintype.equivFin T (false, none)⟩
  have onto : Function.Surjective lab := (Fintype.equivFin T).symm.surjective
  have ta (i : Fin (2 ^ m + 1)) : 1/4 ≤ t i :=
    (uniform_grid_mem quarter_lt_b.le (pow_pos (by decide : 0 < (2 : ℕ)) m) i).1
  rw [finite_late_kernel_labels quarter_pos quarter_lt_b J S.arrival m r lab onto,
      ← realized_grid_identity quarter_pos quarter_lt_b S sc J law t lab r]
  exact S.true_two_grid_price quarter_pos quarter_lt_b sc t ta lab onto r

private theorem squeeze_pinned_error {a l h c f g ε : ℝ} (ep : 0 < ε)
    (cl : |l - c| < ε/4) (ch : |h - c| < ε/4)
    (lo : f ≤ a + ε/4) (hi : a ≤ g + ε/4)
    (fl : |f - l| < ε/4) (gh : |g - h| < ε/4) : |a - c| < ε := by
  rw [abs_lt]
  constructor
  · linarith only [lo, ep, (abs_lt.mp cl).1, (abs_lt.mp fl).1]
  · linarith only [hi, ep, (abs_lt.mp ch).2, (abs_lt.mp gh).2]

theorem complete_late_price_limit (S : SharedIncoming (1/4) size)
    (sc : Tendsto size atTop atTop) (cut : ∀ k, S.L k = quarterSide (temperature (size k)))
    (J : FourWing (1/4) b →ₗᵢ[ℝ] Lp ℝ 2 P)
    (law : ∀ v, HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊ ^ 2)) P) :
    Tendsto (fullCash S) atTop (𝓝 (actualLateKernel quarter_pos quarter_lt_b J S.arrival)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ep' : 0 < ε/4 := by positivity
  obtain ⟨r, rp, close⟩ := finite_late_margin_choice quarter_pos quarter_lt_b J law S.arrival ep'
  obtain ⟨m, ⟨left, right⟩, bracket⟩ := (close.and (S.dyadic_pinned_bracket sc cut rp ep)).exists
  filter_upwards [bracket, Metric.tendsto_nhds.mp (S.moving_dyadic_limit sc J law m r) _ ep',
      Metric.tendsto_nhds.mp (S.moving_dyadic_limit sc J law m (-r)) _ ep'] with k bounds lo hi
  rw [Real.dist_eq] at lo hi ⊢
  exact squeeze_pinned_error ep left right bounds.1 bounds.2 lo hi

#print axioms complete_late_price_limit
end KiwiLean.R007.BlockFourier.MacroBridge.SharedIncoming
