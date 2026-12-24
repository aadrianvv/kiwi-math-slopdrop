import KiwiLean.P5d.ExponentUpper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The second-moment estimate rules out almost sure collapse of
the optimum relative to its expectation on any deterministic sequence
of scales. Use a bounded clip rather than a measurable choice of sets. -/
namespace KiwiLean.P5e
open MeasureTheory KiwiLean.P5d Filter
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d N : ℕ} {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def clipCount (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) (w : WalkPath d) :=
  min 1 ((P5d.count N w:ℝ) / cellMean N B)

theorem clip_meas (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) : Measurable (clipCount N B) :=
  measurable_const.min (((show Measurable (fun n : ℕ ↦ (n:ℝ)) from
    measurable_of_countable _).comp (count_measurable N)).div_const _)

theorem clip_bound (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) (w : WalkPath d) :
    ‖clipCount N B w‖ ≤ 1 := by
  have hh : 0 ≤ cellMean N B := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ clipCount N B w by unfold clipCount; positivity)]
  exact min_le_left _ _

theorem clip_mean (H : BrownianMesh X μ B) (hn : 0 < N) :
    1/216 ≤ ∫ w, clipCount N B w ∂(B : Measure (WalkPath d)) := by
  let ν := (B : Measure (WalkPath d))
  let m := cellMean N B
  have hp : 0 < m := zero_lt_one.trans_le (cellMean_ge_one B hn)
  have hc : Integrable (clipCount N B) ν :=
    (integrable_const (1:ℝ)).mono' (clip_meas N B).aestronglyMeasurable
      (Eventually.of_forall (clip_bound N B))
  have hz : Integrable (fun w ↦ (P5d.count N w:ℝ)) ν :=
    count_integrable _ (count_le N) (fun j ↦ (count_closed N j).measurableSet)
  have hw : ∀ w : WalkPath d, 108*m*(P5d.count N w:ℝ) ≤
      (P5d.count N w:ℝ)^2 + (11664*m^2)*clipCount N B w := by
    intro w
    let x := (P5d.count N w:ℝ)
    change 108*m*x ≤ x^2 + 11664*m^2*min 1 (x/m)
    rcases le_total 1 (x/m) with h | h
    · rw [min_eq_left h]
      linarith only [sq_nonneg (x-54*m),sq_nonneg m]
    · rw [min_eq_right h,show 11664*m^2*(x/m) = 11664*m*x by field_simp]
      have hx : 0 ≤ x := Nat.cast_nonneg _
      linarith only [sq_nonneg x,mul_nonneg hp.le hx]
  have hi := integral_mono (hz.const_mul (108*m))
    ((count_sq_integrable N ν).add (hc.const_mul (11664*m^2))) hw
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add (count_sq_integrable N ν) (hc.const_mul _),
    integral_const_mul] at hi
  change 108*m*m ≤ cellSecond N B + 11664*m^2 * (∫ w, clipCount N B w ∂ν) at hi
  have hs : cellSecond N B ≤ 54*m^2 := H.cell_second hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hi,hs]

theorem no_collapse (H : BrownianMesh X μ B) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) :
    ¬ ∀ᵐ w ∂(B : Measure (WalkPath d)),
      Tendsto (fun n ↦ (P5d.count (q n) w:ℝ) / cellMean (q n) B) atTop (𝓝 0) := by
  intro h
  have ht := tendsto_integral_of_dominated_convergence (μ := (B : Measure (WalkPath d)))
    (F := fun n ↦ clipCount (q n) B) (f := fun _ ↦ 0) (fun _ ↦ (1:ℝ))
    (fun n ↦ (clip_meas _ _).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall (clip_bound _ _)) (by
      filter_upwards [h] with w hw
      simpa only [clipCount,min_eq_right zero_le_one] using
        (tendsto_const_nhds (x := (1:ℝ))).min hw)
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (show (0:ℝ) < 1/216 by norm_num)).exists
  exact hn.not_ge (clip_mean H (hq n))

#print axioms no_collapse
end
end KiwiLean.P5e