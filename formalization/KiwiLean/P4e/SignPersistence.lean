import KiwiLean.P4e.ScalarFibers
import KiwiLean.P4e.LastZeroDensity

/-! Exact reduction of the last-zero law to one-sided persistence.
A grazing zero does not change the probability of the weak barrier event. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory KiwiLean.P4b
open scoped unitInterval
noncomputable section

def weakBelow (y : ℝ) : Set Trajectory := {f | ∀ t : I, y ≤ (t:ℝ) → f t ≤ 0}

theorem measurable_weakBelow (y : ℝ) : MeasurableSet (weakBelow y) := by
  have he : weakBelow y = ⋂ z : {z : I // y ≤ (z:ℝ)}, {f : Trajectory | f z.1 ≤ 0} := by
    ext f
    simp [weakBelow]
  rw [he]
  exact (isClosed_iInter fun _ ↦ isClosed_le (continuous_eval_const _) continuous_const).measurableSet

def below (y : ℝ) := weakBelow y ∩ lastZero ⁻¹' Iio y

theorem measurable_below (y : ℝ) : MeasurableSet (below y) :=
  (measurable_weakBelow y).inter (measurableSet_Iio.preimage measurable_lastZero)

theorem below_iff {y : ℝ} (hy : 0 < y) (f : Trajectory) :
    f ∈ below y ↔ ∀ z : I, y ≤ (z:ℝ) → f z < 0 := by
  constructor
  · rintro ⟨hl,hn⟩ z hz
    exact (hl z hz).lt_of_ne (fun he ↦ not_le.mpr (show lastZero f < y from hn)
      ((lastZero_ge_iff hy f).mpr ⟨z,hz,he⟩))
  · intro h
    refine ⟨fun z hz ↦ (h z hz).le,?_⟩
    change lastZero f < y
    by_contra! h'
    obtain ⟨z,hz,hf⟩ := (lastZero_ge_iff hy f).mp h'
    exact (h z hz).ne hf

theorem lastZero_lt_iff {y : ℝ} (hy : 0 < y) (f : Trajectory) :
    lastZero f < y ↔ f ∈ below y ∨ -f ∈ below y := by
  constructor
  · intro h
    rw [below_iff hy,below_iff hy]
    have hn (z : I) (hz : y ≤ (z:ℝ)) : f z ≠ 0 :=
      fun he ↦ h.not_ge ((lastZero_ge_iff hy f).mpr ⟨z,hz,he⟩)
    rcases le_total (f 1) 0 with hf|hf
    · left
      intro z hz
      by_contra! h'
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (a := z) (b := 1)
        (show z ≤ 1 from z.2.2) f.continuous.continuousOn ⟨hf,h'⟩
      exact hn t (hz.trans ht.1) he
    · right
      intro z hz
      change -f z < 0
      by_contra! h'
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc (a := z) (b := 1)
        (show z ≤ 1 from z.2.2) f.continuous.continuousOn ⟨neg_nonneg.mp h',hf⟩
      exact hn t (hz.trans ht.1) he
  · rintro (hf|hf)
    · exact hf.2
    · rw [below_iff hy] at hf
      by_contra! h
      obtain ⟨t,ht,he⟩ := (lastZero_ge_iff hy f).mp h
      have hh := hf t ht
      simp [he] at hh

variable {H : ℝ} (F : FBM H)

def survival (y : ℝ) := F.μ.real (F.block 1 ⁻¹' weakBelow y)

theorem no_touch (hH : 0 < H) {y : ℝ} (hy : 0 < y) :
    F.μ {ω | F.block 1 ω ∈ weakBelow y ∧ y ≤ lastZero (F.block 1 ω)} = 0 := by
  refine null_scalar_fibers hH F
    ((measurable_weakBelow y).inter (measurableSet_Ici.preimage measurable_lastZero)) ?_
  intro f v w hvw hv hw
  obtain ⟨z,hz,he⟩ := (lastZero_ge_iff hy (f + v • direction hH)).mp hv.2
  have h := hw.1 z hz
  change f z + v*direction hH z = 0 at he
  change f z + w*direction hH z ≤ 0 at h
  linarith [mul_lt_mul_of_pos_right hvw (direction_pos hH (hy.trans_le hz))]

theorem strict_survival_eq (hH : 0 < H) {y : ℝ} (hy : 0 < y) :
    F.μ.real (F.block 1 ⁻¹' below y) = survival F y := by
  apply measureReal_congr
  have hn : ∀ᵐ ω ∂F.μ, ¬ (F.block 1 ω ∈ weakBelow y ∧ y ≤ lastZero (F.block 1 ω)) := by
    rw [ae_iff]
    simpa only [not_not] using no_touch F hH hy
  filter_upwards [hn] with ω h
  apply propext
  exact ⟨fun he ↦ he.1,fun he ↦ ⟨he,not_le.mp (fun h' ↦ h ⟨he,h'⟩)⟩⟩

theorem before_eq_twice (hH : 0 < H) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    before F y = 2 * survival F y := by
  let X := F.block 1
  let Y := fun ω ↦ -X ω
  have hm : Measurable X := F.block_measurable 1
  have hm' : Measurable Y := hm.neg
  have hsym : F.μ.real (Y ⁻¹' below y) = F.μ.real (X ⁻¹' below y) := by
    rw [← map_measureReal_apply hm' (measurable_below y),
      ← map_measureReal_apply hm (measurable_below y)]
    exact congrArg (fun m : Measure Trajectory ↦ m.real (below y)) (block_neg_law F)
  have he : {ω | lastZero (F.block 1 ω) < y} = (X ⁻¹' below y) ∪ (Y ⁻¹' below y) := by
    ext ω
    exact lastZero_lt_iff hy (X ω)
  have hd : Disjoint (X ⁻¹' below y) (Y ⁻¹' below y) := by
    rw [Set.disjoint_left]
    intro ω hx hy₁
    have h₁ := (below_iff hy (X ω)).mp hx 1 hy'
    have h₂ := (below_iff hy (Y ω)).mp hy₁ 1 hy'
    change -X ω 1 < 0 at h₂
    linarith
  rw [before,he,measureReal_union hd ((measurable_below y).preimage hm'),hsym,
    ← two_mul,← strict_survival_eq F hH hy]

#print axioms no_touch
#print axioms before_eq_twice
end
end KiwiLean.P4e
