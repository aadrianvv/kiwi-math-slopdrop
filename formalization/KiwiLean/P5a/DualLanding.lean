import KiwiLean.P5a.DualDefect

/-! Landing after n fresh observations strictly before the next
skeleton exit. The transition uses exactly the two clipped distances
used by the event chain. -/
namespace KiwiLean.P5a.Crossing.Dual.Local
open MeasureTheory
noncomputable section

def edges (R z : ℝ) : Proposal := (R+z,R-z)

def land (π : Measure Proposal) (R : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, z => if |z| < R then f z else 0
  | n+1, f, z =>
    if |z| < R then ∫ p,
      quote (fun y ↦ land π R n f (z+y))
        (clipped p (edges R z)) (clipped p (edges R z)) ∂π else 0

variable {π : Measure Proposal} {R z : ℝ} {f : ℝ → ℝ}

theorem edges_live (hz : |z| < R) : live (edges R z) :=
  ⟨neg_lt_iff_pos_add'.mp (abs_lt.mp hz).1,sub_pos.mpr (abs_lt.mp hz).2⟩

theorem land_out (π : Measure Proposal) (f : ℝ → ℝ) (n : ℕ) (hz : ¬ |z| < R) :
    land π R n f z = 0 := by cases n <;> simp [land,hz]

theorem land_add (π : Measure Proposal) (R : ℝ) (n k : ℕ) (f : ℝ → ℝ) :
    land π R (n+k) f = land π R k (land π R n f) := by
  induction k with
  | zero =>
    funext z
    change land π R n f z = if |z| < R then land π R n f z else 0
    split
    · rfl
    next h => exact land_out π f n h
  | succ k ih =>
    funext z
    rw [Nat.add_succ]
    simp only [land,ih]

variable [IsProbabilityMeasure π]

theorem fresh_test (hp : ∀ᵐ p ∂π, live p) (hf : Test f) :
    (∫ y, f y ∂singleLaw π) = ∫ p, quote f p p ∂π := by
  have hi : Integrable (fun z ↦ f (payOne z)) (π.prod unitLaw) :=
    (hf.int (μ := singleLaw π)).comp_measurable payOne_meas
  unfold singleLaw
  rw [integral_map payOne_meas.aemeasurable hf.1.aestronglyMeasurable,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hp] with p hw
  let A : Gap := ⟨p.1,p.2,hw.1,hw.2⟩
  have h := A.step_average A hf.1
  simp only [Gap.step,min_self] at h
  change (∫ t, f (jump A.l A.u t) ∂unitLaw) = quote f p p
  rw [h]
  simp [quote,Gap.average,Gap.meet,A]

theorem land_test (hp : ∀ᵐ p ∂π, live p) (hf : Test f) (R : ℝ) (n : ℕ) :
    Test (land π R n f) := by
  have he : MeasurableSet {z : ℝ | |z| < R} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  induction n with
  | zero =>
    refine ⟨Measurable.ite he hf.1 measurable_const,fun z ↦ ?_⟩
    rw [land]
    split
    · exact hf.2 _
    · norm_num
  | succ n ih =>
    let c (w : ℝ × Proposal) := clipped w.2 (edges R w.1)
    have hc : Measurable c :=
      (measurable_snd.fst.min (measurable_const.add measurable_fst)).prodMk
        (measurable_snd.snd.min (measurable_const.sub measurable_fst))
    have hm : Measurable (fun w : ℝ × Proposal ↦
        quote (fun y ↦ land π R n f (w.1+y)) (c w) (c w)) :=
      ((hc.snd.mul (ih.1.comp (measurable_fst.add hc.fst.neg))).add
        (hc.fst.mul (ih.1.comp (measurable_fst.add hc.snd)))).div (hc.fst.add hc.snd)
    refine ⟨Measurable.ite he hm.stronglyMeasurable.integral_prod_right'.measurable
      measurable_const,fun z ↦ ?_⟩
    rw [land]
    split
    next hz =>
      have hh := edges_live hz
      have hb (p : Proposal) (hw : live p) :=
        quote_bounds (ih.shift z).2 (clipped p (edges R z))
          (show live (clipped p (edges R z)) from ⟨lt_min hw.1 hh.1,lt_min hw.2 hh.2⟩)
      exact ⟨integral_nonneg_of_ae (hp.mono fun _ hw ↦ (hb _ hw).1),
        (integral_mono_ae (clip_integrable hp hh (ih.shift z).1 (ih.shift z).2)
          (integrable_const 1) (hp.mono fun _ hw ↦ (hb _ hw).2)).trans_eq (by simp)⟩
    · norm_num

theorem vanishing (π : Measure Proposal) (R : ℝ) (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    (∀ y, y ≤ -(edges R z).1 → land π R n f (z+y) = 0) ∧
    (∀ y, (edges R z).2 ≤ y → land π R n f (z+y) = 0) := by
  constructor <;> intro y hy <;> apply land_out <;> rw [abs_lt] <;>
    simp only [edges] at hy <;> intro h <;> linarith

theorem land_le_free (hp : ∀ᵐ p ∂π, live p) (hf : Test f) (R : ℝ) (n : ℕ) (z : ℝ) :
    land π R n f z ≤ free (singleLaw π) n f z := by
  induction n generalizing z with
  | zero => rw [land,free]; split <;> simp [(hf.2 z).1]
  | succ n ih =>
    rw [land]
    split
    next hz =>
      have hh := edges_live hz
      have hs := (land_test hp hf R n).shift z
      have he := vanishing π R n f z
      have hi : Integrable (fun p ↦ quote (fun y ↦ land π R n f (z+y)) p p) π := by
        refine (integrable_const 1).mono' (quote_meas hs.1 measurable_id
          measurable_id).aestronglyMeasurable ?_
        filter_upwards [hp] with p hw
        have hb := quote_bounds hs.2 p hw
        exact (Real.norm_of_nonneg hb.1).le.trans hb.2
      have hl := integral_mono_ae (clip_integrable hp hh hs.1 hs.2) hi
        (hp.mono fun _ hw ↦ clip_upper hw hh (fun y ↦ (hs.2 y).1) he.1 he.2)
      rw [← fresh_test hp hs] at hl
      exact hl.trans (integral_mono hs.int (((hf.steps (singleLaw π) n).shift z).int)
        (fun y ↦ ih (z+y)))
    · exact ((hf.steps (singleLaw π) _).2 z).1

#print axioms land_le_free
end
end KiwiLean.P5a.Crossing.Dual.Local
