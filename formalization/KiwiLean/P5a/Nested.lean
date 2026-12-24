module
public import KiwiLean.P5a.BandPlan
public import KiwiLean.P5a.QueryCount
public import KiwiLean.P5a.QueryOrder

/-! A concrete scan of all nested query cells. -/
@[expose] public section
namespace KiwiLean.P5a.Query
open MeasureTheory ProbabilityTheory Real Finset

variable {k m a h : ℕ} {δ : ℝ}

structure Window (k m h : ℕ) (δ : ℝ) : Prop where
  pos : 0 < k
  roots : k ≤ m
  amplitude : 0 < δ
  slope : 2*δ*h ≤ 1/2
  cut : ∀ j < h, 100 ≤ (k:ℝ)*δ*width j

noncomputable def bandSize (k m : ℕ) (δ : ℝ) (i : ℕ) :=
  rows k (scanLevel i) * ranks m δ (scanLevel i)

namespace Window
variable (w : Window k m h δ)

include w in
theorem slope_at {j : ℕ} (hj : j < h) : 2*δ*(j+1 : ℕ) ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj)
    (mul_pos (by norm_num) w.amplitude).le).trans w.slope

noncomputable def schedule (w : Window k m h δ) :
    Schedule k m (scanLength h) δ (bandSize k m δ) where
  level := scanLevel
  label := scanCell
  mono := scanLevel_mono
  unique := scan_injective
  read i s := trim (signs s) k m δ (scanLevel i) (scanCell i) le_rfl
  inside i hi s := trim_mem (signs s) w.pos w.roots w.amplitude (w.slope_at (scanLevel_lt hi))
    (w.cut _ (scanLevel_lt hi)) (scanCell_lt i) le_rfl

include w in
theorem size_lower {i : ℕ} (hi : i < scanLength h) :
    (k:ℝ)*m*δ*(width (scanLevel i))^2/30 ≤ bandSize k m δ i :=
  rectangle_size w.roots w.amplitude (w.slope_at (scanLevel_lt hi)) (w.cut _ (scanLevel_lt hi))

include w in
theorem enough (ha : k*a ≤ m) {i : ℕ} (hi : i < scanLength h) :
    a ≤ bandSize k m δ i := by
  have hd := w.amplitude
  have hu := width_pos (scanLevel i)
  have hcut := w.cut _ (scanLevel_lt hi)
  have hw : 10000 ≤ ((k:ℝ)*δ*width (scanLevel i))^2 := by nlinarith
  have hδ : δ ≤ 1 := by
    have hs := w.slope_at (scanLevel_lt hi)
    rw [Nat.cast_succ] at hs
    linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (scanLevel i))]
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (w.size_lower hi)
  apply le_of_mul_le_mul_right _ hd
  have hka : (k:ℝ)*a ≤ m := by exact_mod_cast ha
  linarith only [mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right hka (show 0 ≤ (k:ℝ)*δ^2*width (scanLevel i)^2 by positivity),
    Nat.cast_nonneg (α := ℝ) a]

/-- Each round contributes the same lower bound, despite having more
cells and fewer ranks per cell than the preceding round. -/
theorem nested_gain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Grid → Ω → ℕ} (hz : iIndepFun Z μ) (hm : ∀ j, Measurable (Z j))
    (hl : ∀ j l, μ.real {ω | Z j ω = l} = generationMass a l)
    (ha : 1 ≤ a) (hka : k*a ≤ m)
    {G : Set Ω} (hG : MeasurableSet G) (hp : μ.real Gᶜ ≤ 1/2048) :
    (h:ℝ) * √((k:ℝ)*a*m*δ) / 192 ≤
      ∫ ω, ∑ i ∈ range (scanLength h), G.indicator (w.schedule.plan.reward Z i) ω ∂μ := by
  have hd := w.amplitude
  have hu := w.schedule.disjoint (w.pos.trans_le w.roots) hd
  refine le_trans ?_ (w.schedule.plan.retained_gain hu hz hm hl ha
    (fun _ hi => w.enough hka hi) hG hp)
  let M := √((k:ℝ)*a*m*δ)
  calc
    _ = ∑ i ∈ range (scanLength h), width (scanLevel i)*M/192 := by
      rw [← sum_div,← sum_mul,sum_scan_width]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have hw := width_pos (scanLevel i)
      have hs := mul_le_mul_of_nonneg_right (w.size_lower (mem_range.mp hi))
        (Nat.cast_nonneg (α := ℝ) a)
      have hs' : width (scanLevel i)*M ≤ 6*√((bandSize k m δ i:ℝ)*a) := by
        rw [← sq_le_sq₀ (by unfold M; positivity) (by positivity)]
        unfold M
        rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
        linarith only [hs,show 0 ≤ (bandSize k m δ i:ℝ)*a by positivity]
      linarith only [hs']

end Window
end KiwiLean.P5a.Query
