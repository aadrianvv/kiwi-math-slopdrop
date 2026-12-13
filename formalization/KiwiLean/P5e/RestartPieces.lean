import KiwiLean.P5e.RestartHit

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

abbrev Stopped := ℝ≥0 × Path

def clip (x : Path) (s : ℝ≥0) : Path where
  toFun t := x (min t s)
  continuous_toFun := x.continuous.comp (continuous_id.min continuous_const)

@[simp] theorem clip_apply (x : Path) (s t : ℝ≥0) : clip x s t = x (min t s) := rfl

theorem clip_meas : Measurable (fun z : Path × ℝ≥0 => clip z.1 z.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun z : Path × ℝ≥0 => z.1 (min t z.2))
  have hc : Continuous (fun z : Path × ℝ≥0 => z.1 (min t z.2)) :=
    continuous_fst.eval (continuous_const.min continuous_snd)
  exact hc.measurable

def stopPart (τ : Path → ℝ≥0∞) (x : Path) : Stopped :=
  ((τ x).toNNReal,clip x (τ x).toNNReal)

theorem legal_part {τ : Path → ℝ≥0∞} (h : Stop τ) : Legal τ (stopPart τ) := by
  have hm := ENNReal.measurable_toNNReal.comp h.meas
  refine ⟨hm.prodMk (clip_meas.comp (measurable_id.prodMk hm)),?_⟩
  intro x y hx he
  rw [stopPart,stopPart,h.equal_of_agree hx he]
  exact Prod.ext rfl (ContinuousMap.ext fun _ => he _ (min_le_right _ _))

def parts (τ : Path → ℝ≥0∞) (i : ℕ) (x : Path) := stopPart τ ((fresh τ)^[i] x)

theorem parts_meas {τ : Path → ℝ≥0∞} (ht : Stop τ) (i : ℕ) : Measurable (parts τ i) :=
  (legal_part ht).1.comp ((fresh_meas ht).iterate i)

def clock (τ : Path → ℝ≥0∞) (x : Path) (i : ℕ) :=
  ∑ j ∈ Finset.range i, (parts τ j x).1

@[simp] theorem clock_zero (τ : Path → ℝ≥0∞) (x : Path) : clock τ x 0 = 0 := by
  simp [clock]

theorem clock_succ (τ : Path → ℝ≥0∞) (x : Path) (i : ℕ) :
    clock τ x (i+1) = clock τ x i + (parts τ i x).1 := Finset.sum_range_succ _ _

theorem iterate_fresh (τ : Path → ℝ≥0∞) (x : Path) (hx : x 0 = 0) (i : ℕ) :
    (fresh τ)^[i] x = shift x (clock τ x i) := by
  induction i with
  | zero =>
    apply ContinuousMap.ext
    intro t
    simp [hx]
  | succ i ih =>
    rw [Function.iterate_succ_apply',fresh,clock_succ]
    change shift ((fresh τ)^[i] x) (parts τ i x).1 = _
    rw [ih,shift_add]

theorem parts_path (τ : Path → ℝ≥0∞) (x : Path) (hx : x 0 = 0) (i : ℕ) (t : ℝ≥0) :
    (parts τ i x).2 t =
      x (clock τ x i + min t (parts τ i x).1) - x (clock τ x i) := by
  change (fresh τ)^[i] x (min t (parts τ i x).1) = _
  rw [iterate_fresh τ x hx,shift_apply]

end
end KiwiLean.P5e.Restart
