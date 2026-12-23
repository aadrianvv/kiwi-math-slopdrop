module

public import KiwiLean.S0512.Endpoints

@[expose] public section

namespace KiwiLean.S0512

noncomputable section

def unconstrainedF (d x : ℝ) : ℝ :=
  if x ≤ forecastE d then 1 / (1 + forecastE d)
  else if d ≤ x then -1 / (1 + forecastE d) else 0

lemma unconstrainedQ_low {d x : ℝ} (hx : x ≤ forecastE d) :
    x * unconstrainedF d x = x / (1 + forecastE d) := by
  simp [unconstrainedF, hx]
  ring

lemma unconstrainedQ_high {d x : ℝ} (hd : 1 / 2 < d) (hx : d ≤ x) :
    x * unconstrainedF d x = -(x / (1 + forecastE d)) := by
  have hl : ¬x ≤ forecastE d := by
    unfold forecastE at *
    linarith
  simp [unconstrainedF, hl, hx]
  ring

lemma unconstrainedR_low {d x : ℝ} (hx : x ≤ forecastE d) :
    (1 - x) * unconstrainedF d x = (1 - x) / (1 + forecastE d) := by
  simp [unconstrainedF, hx]
  ring

lemma unconstrainedR_high {d x : ℝ} (hd : 1 / 2 < d) (hx : d ≤ x) :
    (1 - x) * unconstrainedF d x = -((1 - x) / (1 + forecastE d)) := by
  have hl : ¬x ≤ forecastE d := by
    unfold forecastE at *
    linarith
  simp [unconstrainedF, hl, hx]
  ring

lemma unconstrainedQ_le {d x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx0 : 0 ≤ x) :
    x * unconstrainedF d x ≤ forecastE d / (1 + forecastE d) := by
  have hA : 0 < 1 + forecastE d := by
    unfold forecastE
    linarith
  have he0 : 0 ≤ forecastE d := by
    unfold forecastE
    linarith
  by_cases hl : x ≤ forecastE d
  · rw [unconstrainedQ_low hl]
    exact (div_le_div_iff_of_pos_right hA).mpr hl
  · by_cases hh : d ≤ x
    · rw [unconstrainedQ_high hd hh]
      have hxA : 0 ≤ x / (1 + forecastE d) := div_nonneg hx0 hA.le
      have heA : 0 ≤ forecastE d / (1 + forecastE d) := div_nonneg he0 hA.le
      linarith
    · simp only [unconstrainedF, hl, hh, ↓reduceIte, mul_zero]
      exact div_nonneg he0 hA.le

lemma neg_forecastE_div_le_unconstrainedR {d x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx1 : x ≤ 1) :
    -(forecastE d / (1 + forecastE d)) ≤ (1 - x) * unconstrainedF d x := by
  have hA : 0 < 1 + forecastE d := by
    unfold forecastE
    linarith
  have he0 : 0 ≤ forecastE d := by
    unfold forecastE
    linarith
  by_cases hl : x ≤ forecastE d
  · rw [unconstrainedR_low hl]
    have h₁ : 0 ≤ (1 - x) / (1 + forecastE d) :=
      div_nonneg (sub_nonneg.mpr hx1) hA.le
    have heA : 0 ≤ forecastE d / (1 + forecastE d) := div_nonneg he0 hA.le
    linarith
  · by_cases hh : d ≤ x
    · rw [unconstrainedR_high hd hh]
      have hdiv : (1 - x) / (1 + forecastE d) ≤ forecastE d / (1 + forecastE d) := by
        apply (div_le_div_iff_of_pos_right hA).mpr
        unfold forecastE at *
        linarith
      linarith
    · simp only [unconstrainedF, hl, hh, ↓reduceIte, mul_zero]
      exact neg_nonpos.mpr (div_nonneg he0 hA.le)

lemma flatS_add_gap_div {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    flatS d + d / (1 + forecastE d) = 1 := by
  have hden : 2 - d ≠ 0 := by linarith
  unfold flatS forecastE
  field_simp [hden]
  ring

lemma unconstrained_dual_false {d x y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (if d ≤ |x - y| then (1 : ℝ) else 0) ≤
      flatS d + (0 - x) * unconstrainedF d x + (0 - y) * unconstrainedF d y := by
  have hA : 0 < 1 + forecastE d := by
    unfold forecastE
    linarith
  have hqx := unconstrainedQ_le hd hd1 hx0
  have hqy := unconstrainedQ_le hd hd1 hy0
  rw [show flatS d + (0 - x) * unconstrainedF d x + (0 - y) * unconstrainedF d y =
    flatS d - (x * unconstrainedF d x) - (y * unconstrainedF d y) by ring]
  by_cases hD : d ≤ |x - y|
  · simp only [hD, ↓reduceIte]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hD
      have hxl : x ≤ forecastE d := by
        unfold forecastE
        linarith
      have hyh : d ≤ y := by linarith
      rw [unconstrainedQ_low hxl, unconstrainedQ_high hd hyh]
      have hgap : x / (1 + forecastE d) - y / (1 + forecastE d) ≤
          -(d / (1 + forecastE d)) := by
        rw [← sub_div]
        simpa only [neg_div] using
          (div_le_div_iff_of_pos_right hA).mpr (show x - y ≤ -d by linarith)
      have hS := flatS_add_gap_div hd hd1
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hD
      have hyl : y ≤ forecastE d := by
        unfold forecastE
        linarith
      have hxh : d ≤ x := by linarith
      rw [unconstrainedQ_high hd hxh, unconstrainedQ_low hyl]
      have hgap : y / (1 + forecastE d) - x / (1 + forecastE d) ≤
          -(d / (1 + forecastE d)) := by
        rw [← sub_div]
        simpa only [neg_div] using
          (div_le_div_iff_of_pos_right hA).mpr (show y - x ≤ -d by linarith)
      have hS := flatS_add_gap_div hd hd1
      linarith
  · simp only [hD, ↓reduceIte]
    change 0 ≤ flatS d - (x * unconstrainedF d x) - (y * unconstrainedF d y)
    have hSeq : flatS d = 2 * (forecastE d / (1 + forecastE d)) := by
      unfold flatS
      ring
    rw [hSeq]
    linarith

lemma unconstrained_dual_true {d x y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (if d ≤ |x - y| then (1 : ℝ) else 0) ≤
      flatS d + (1 - x) * unconstrainedF d x + (1 - y) * unconstrainedF d y := by
  have hA : 0 < 1 + forecastE d := by
    unfold forecastE
    linarith
  have hrx := neg_forecastE_div_le_unconstrainedR hd hd1 hx1
  have hry := neg_forecastE_div_le_unconstrainedR hd hd1 hy1
  by_cases hD : d ≤ |x - y|
  · simp only [hD, ↓reduceIte]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hD
      have hxl : x ≤ forecastE d := by
        unfold forecastE
        linarith
      have hyh : d ≤ y := by linarith
      rw [unconstrainedR_low hxl, unconstrainedR_high hd hyh]
      have hgap : d / (1 + forecastE d) ≤
          (1 - x) / (1 + forecastE d) - (1 - y) / (1 + forecastE d) := by
        rw [show (1 - x) / (1 + forecastE d) - (1 - y) / (1 + forecastE d) =
          (y - x) / (1 + forecastE d) by ring]
        exact (div_le_div_iff_of_pos_right hA).mpr (show d ≤ y - x by linarith)
      have hS := flatS_add_gap_div hd hd1
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hD
      have hyl : y ≤ forecastE d := by
        unfold forecastE
        linarith
      have hxh : d ≤ x := by linarith
      rw [unconstrainedR_high hd hxh, unconstrainedR_low hyl]
      have hgap : d / (1 + forecastE d) ≤
          (1 - y) / (1 + forecastE d) - (1 - x) / (1 + forecastE d) := by
        rw [show (1 - y) / (1 + forecastE d) - (1 - x) / (1 + forecastE d) =
          (x - y) / (1 + forecastE d) by ring]
        exact (div_le_div_iff_of_pos_right hA).mpr (show d ≤ x - y by linarith)
      have hS := flatS_add_gap_div hd hd1
      linarith
  · simp only [hD, ↓reduceIte]
    have hSeq : flatS d = 2 * (forecastE d / (1 + forecastE d)) := by
      unfold flatS
      ring
    rw [hSeq]
    linarith

lemma calibrated_unconstrained_upper {Ω : Type*} [Fintype Ω]
    {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ} {d : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1)
    (hmass : ∀ ω, 0 ≤ mass ω) (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y d ≤ flatS d := by
  classical
  have hpoint : ∀ ω, (if d ≤ |X ω - Y ω| then (1 : ℝ) else 0) ≤
      flatS d * General.outcome (B ω) + flatS d * (1 - General.outcome (B ω)) +
        (General.outcome (B ω) - X ω) * unconstrainedF d (X ω) +
        (General.outcome (B ω) - Y ω) * unconstrainedF d (Y ω) := by
    intro ω
    cases hB : B ω
    · simpa [General.outcome, hB] using
        (unconstrained_dual_false hd hd1 (hX0 ω) (hX1 ω) (hY0 ω) (hY1 ω))
    · simpa [General.outcome, hB] using
        (unconstrained_dual_true hd hd1 (hX0 ω) (hX1 ω) (hY0 ω) (hY1 ω))
  have h := General.expectation_dual_bound (mass := mass) (B := B) (X := X) (Y := Y)
    (f := unconstrainedF d) (g := unconstrainedF d) (a := flatS d) (c := flatS d) (d := d)
    hmass hmass1 hX hY hpoint
  have hS : flatS d * General.prior mass B + flatS d * (1 - General.prior mass B) = flatS d := by
    ring
  rwa [hS] at h

end

end KiwiLean.S0512
