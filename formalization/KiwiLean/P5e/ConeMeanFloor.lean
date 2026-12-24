import KiwiLean.P5e.ConeCellRates

/-! A weak optimum for a cone does not collapse almost surely relative
to its mean on any fixed sequence of scales. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory KiwiLean.P5d KiwiLean.P5e.Squash Filter
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d N : ℕ} {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}
    {K : Set (VectorD d)}

def cutoff (K : Set (VectorD d)) (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) (w : WalkPath d) :=
  min 1 ((cells K N w:ℝ) / cellAvg K N B)

theorem cutoff_meas (hk : IsClosed K) (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) : Measurable (cutoff K N B) :=
  measurable_const.min (((show Measurable (fun n : ℕ ↦ (n:ℝ)) from
    measurable_of_countable _).comp (cells_measurable hk N)).div_const _)

theorem cutoff_bound (K : Set (VectorD d)) (N : ℕ) (B : ProbabilityMeasure (WalkPath d)) (w : WalkPath d) :
    ‖cutoff K N B w‖ ≤ 1 := by
  have hh : 0 ≤ cellAvg K N B := integral_nonneg (fun _ ↦ Nat.cast_nonneg _)
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ cutoff K N B w by unfold cutoff; positivity)]
  exact min_le_left _ _

theorem cutoff_mean (hk : Pointed K) (H : BrownianMesh X μ B) (hn : 0 < N) :
    1/216 ≤ ∫ w, cutoff K N B w ∂(B : Measure (WalkPath d)) := by
  let ν := (B : Measure (WalkPath d))
  let m := cellAvg K N B
  have hp : 0 < m := zero_lt_one.trans_le (mean_one hk.closed B hn)
  have hc : Integrable (cutoff K N B) ν :=
    (integrable_const (1:ℝ)).mono' (cutoff_meas hk.closed N B).aestronglyMeasurable
      (Eventually.of_forall (cutoff_bound K N B))
  have hz : Integrable (fun w ↦ (cells K N w:ℝ)) ν :=
    cells_int hk.closed N _
  have hw : ∀ w : WalkPath d, 108*m*(cells K N w:ℝ) ≤
      (cells K N w:ℝ)^2 + (11664*m^2)*cutoff K N B w := by
    intro w
    let x := (cells K N w:ℝ)
    change 108*m*x ≤ x^2 + 11664*m^2*min 1 (x/m)
    rcases le_total 1 (x/m) with h | h
    · rw [min_eq_left h]
      linarith only [sq_nonneg (x-54*m),sq_nonneg m]
    · rw [min_eq_right h,show 11664*m^2*(x/m) = 11664*m*x by field_simp]
      have hx : 0 ≤ x := Nat.cast_nonneg _
      linarith only [sq_nonneg x,mul_nonneg hp.le hx]
  have hi := integral_mono (hz.const_mul (108*m))
    ((square_int hk.closed N ν).add (hc.const_mul (11664*m^2))) hw
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,integral_add (square_int hk.closed N ν) (hc.const_mul _),
    integral_const_mul] at hi
  change 108*m*m ≤ moment K N B + 11664*m^2 * (∫ w, cutoff K N B w ∂ν) at hi
  have hs : moment K N B ≤ 54*m^2 := cell_second hk H hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hi,hs]

theorem no_collapse (hk : Pointed K) (H : BrownianMesh X μ B) (q : ℕ → ℕ) (hq : ∀ n, 0 < q n) :
    ¬ ∀ᵐ w ∂(B : Measure (WalkPath d)),
      Tendsto (fun n ↦ (cells K (q n) w:ℝ) / cellAvg K (q n) B) atTop (𝓝 0) := by
  intro h
  have ht := tendsto_integral_of_dominated_convergence (μ := (B : Measure (WalkPath d)))
    (F := fun n ↦ cutoff K (q n) B) (f := fun _ ↦ 0) (fun _ ↦ (1:ℝ))
    (fun n ↦ (cutoff_meas hk.closed _ _).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall (cutoff_bound K _ _)) (by
      filter_upwards [h] with w hw
      simpa only [cutoff,min_eq_right zero_le_one] using
        (tendsto_const_nhds (x := (1:ℝ))).min hw)
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (show (0:ℝ) < 1/216 by norm_num)).exists
  exact hn.not_ge (cutoff_mean hk H (hq n))

#print axioms no_collapse
end
end KiwiLean.P5e.KOrder