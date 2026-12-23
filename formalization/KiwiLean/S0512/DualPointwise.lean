module

public import KiwiLean.S0512.General

@[expose] public section

namespace KiwiLean.S0512

open scoped BigOperators

noncomputable section

def forecastE (d : ℝ) : ℝ := 1 - d

def lowQ (d l u : ℝ) : ℝ :=
  if u = forecastE d then dualC d l / 2 else
    min (dualC d l / 2)
      (dualC d l - 1 + dualA d l * (u + d) / (2 * (forecastE d - u)))

def forecastQ (d l x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ forecastE d then lowQ d l x else
    if x < d then 0 else if x ≤ 1 then dualC d l - 1 - lowQ d l (x - d) else 0

def forecastF (d l x : ℝ) : ℝ :=
  if x = 0 then 0 else forecastQ d l x / x

def forecastR (d l x : ℝ) : ℝ :=
  (1 - x) * forecastF d l x

lemma mul_forecastF (d l x : ℝ) : x * forecastF d l x = forecastQ d l x := by
  by_cases hx : x = 0
  · simp [forecastF, forecastQ, hx]
  · simp [forecastF, hx, mul_div_cancel₀ _ hx]

lemma dual_outcome_false (d l a c X Y : ℝ) :
    a * General.outcome false + c * (1 - General.outcome false) +
      (General.outcome false - X) * forecastF d l X +
        (General.outcome false - Y) * forecastF d l Y =
      c - forecastQ d l X - forecastQ d l Y := by
  have hX := mul_forecastF d l X
  have hY := mul_forecastF d l Y
  simp only [General.outcome, Bool.false_eq_true, ↓reduceIte] at *
  ring_nf at *
  linarith

lemma dual_outcome_true (d l a c X Y : ℝ) :
    a * General.outcome true + c * (1 - General.outcome true) +
      (General.outcome true - X) * forecastF d l X +
        (General.outcome true - Y) * forecastF d l Y =
      a + forecastR d l X + forecastR d l Y := by
  simp [General.outcome, forecastR]

lemma forecastQ_of_high {d l x : ℝ} (hd : 1 / 2 < d) (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hdx : d ≤ x) : forecastQ d l x = dualC d l - 1 - lowQ d l (x - d) := by
  have hed : forecastE d < d := by
    unfold forecastE
    linarith
  have hex : ¬x ≤ forecastE d := not_le_of_gt (hed.trans_le hdx)
  simp [forecastQ, not_le_of_gt hx0, hex, not_lt_of_ge hdx, hx1]

lemma forecastR_high {d l x : ℝ} (hd : 1 / 2 < d) (hx0 : 0 < x)
    (hx1 : x < 1) (hdx : d ≤ x) :
    forecastR d l x = max ((dualC d l / 2 - 1) * (1 - x) / x) (-dualA d l / 2) := by
  rw [forecastR, forecastF, ite_eq_right hx0.ne', forecastQ_of_high hd hx0 hx1.le hdx]
  have hu : x - d ≠ forecastE d := by
    intro h
    have hx : x = 1 := by
      unfold forecastE at h
      linarith
    linarith
  rw [lowQ, ite_eq_right hu]
  have hden : forecastE d - (x - d) = 1 - x := by
    unfold forecastE
    ring
  rw [hden]
  have hxd : x - d + d = x := by ring
  rw [hxd]
  have hpos : 0 < (1 - x) / x := div_pos (by linarith) hx0
  rcases le_total (dualC d l / 2)
    (dualC d l - 1 + dualA d l * x / (2 * (1 - x))) with h | h
  · rw [min_eq_left h]
    have hcompare : -dualA d l / 2 ≤ (dualC d l / 2 - 1) * (1 - x) / x := by
      have hh := mul_le_mul_of_nonneg_right h hpos.le
      field_simp [hx0.ne', (sub_pos.mpr hx1).ne'] at hh ⊢
      nlinarith
    rw [max_eq_left hcompare]
    field_simp [hx0.ne']
    ring
  · rw [min_eq_right h]
    have hcompare : (dualC d l / 2 - 1) * (1 - x) / x ≤ -dualA d l / 2 := by
      have hh := mul_le_mul_of_nonneg_right h hpos.le
      field_simp [hx0.ne', (sub_pos.mpr hx1).ne'] at hh ⊢
      nlinarith
    rw [max_eq_right hcompare]
    field_simp [hx0.ne', (sub_pos.mpr hx1).ne']
    ring

lemma forecast_ratio_mono {d u : ℝ} (hd : 0 < d) (he : 0 < forecastE d)
    (hu : 0 ≤ u) (huE : u < forecastE d) :
    d / (2 * forecastE d) ≤ (u + d) / (2 * (forecastE d - u)) := by
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * forecastE d)
    (by positivity : 0 < 2 * (forecastE d - u))]
  nlinarith [mul_nonneg hu (show 0 ≤ forecastE d + d by positivity)]

lemma lowQ_nonneg {d l u : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hu : 0 ≤ u) (huE : u ≤ forecastE d) (ha : 0 ≤ dualA d l)
    (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l) :
    0 ≤ lowQ d l u := by
  have hd0 : 0 < d := by linarith
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  by_cases hue : u = forecastE d
  · subst u
    rw [lowQ, ite_eq_left rfl]
    linarith
  · have huLt : u < forecastE d := lt_of_le_of_ne huE hue
    have hratio : d / (2 * forecastE d) ≤
        (u + d) / (2 * (forecastE d - u)) :=
      forecast_ratio_mono hd0 he hu huLt
    have hU0 : 0 ≤ dualC d l - 1 + dualA d l * d / (2 * forecastE d) := by
      let k : ℝ := 2 * forecastE d / d
      have hk : 0 < k := by
        dsimp [k]
        positivity
      have hb : (1 - dualC d l) * k ≤ dualA d l := by
        dsimp [k]
        convert hbound using 1
        ring
      have hAeq : dualA d l * d / (2 * forecastE d) = dualA d l / k := by
        dsimp [k]
        field_simp [hd0.ne', he.ne']
      have hle : 1 - dualC d l ≤ dualA d l * d / (2 * forecastE d) := by
        rw [hAeq, le_div_iff₀ hk]
        exact hb
      linarith
    have hUu : dualC d l - 1 + dualA d l * d / (2 * forecastE d) ≤
        dualC d l - 1 + dualA d l * (u + d) / (2 * (forecastE d - u)) := by
      have h := mul_le_mul_of_nonneg_left hratio ha
      convert add_le_add_left h (dualC d l - 1) using 1 <;> ring
    have hU : 0 ≤ dualC d l - 1 +
        dualA d l * (u + d) / (2 * (forecastE d - u)) := hU0.trans hUu
    rw [lowQ, ite_eq_right hue]
    exact le_min (by linarith) hU

lemma forecastR_low_nonneg {d l x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hx : 0 < x) (hxE : x ≤ forecastE d) (ha : 0 ≤ dualA d l)
    (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l) :
    0 ≤ forecastR d l x := by
  have he1 : forecastE d < 1 := by
    unfold forecastE
    linarith
  have hq : forecastQ d l x = lowQ d l x := by
    simp [forecastQ, not_le_of_gt hx, hxE]
  rw [forecastR, forecastF, ite_eq_right hx.ne', hq]
  exact mul_nonneg (by linarith) (div_nonneg (lowQ_nonneg hd hd1 hx.le hxE ha hc hbound) hx.le)

lemma neg_dualA_div_two_le_forecastR {d l x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    -dualA d l / 2 ≤ forecastR d l x := by
  have ha' : -dualA d l / 2 ≤ 0 := by linarith
  by_cases hxzero : x = 0
  · subst x
    simpa [forecastR, forecastF] using ha'
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
    by_cases hxE : x ≤ forecastE d
    · have h := forecastR_low_nonneg hd hd1 hxpos hxE ha hc hbound
      linarith
    · by_cases hxd : x < d
      · have hq : forecastQ d l x = 0 := by
          simp [forecastQ, not_le_of_gt hxpos, hxE, hxd]
        rw [forecastR, forecastF, ite_eq_right hxpos.ne', hq]
        simpa using ha'
      · by_cases hx1' : x < 1
        · rw [forecastR_high hd hxpos hx1' (le_of_not_gt hxd)]
          exact le_max_right _ _
        · have hxone : x = 1 := by linarith
          subst x
          simpa [forecastR] using ha'

lemma lowQ_le_half (d l u : ℝ) : lowQ d l u ≤ dualC d l / 2 := by
  by_cases h : u = forecastE d <;> simp [lowQ, h]

lemma sub_half_le_lowQ {d l u : ℝ} (hd : 0 < d) (_he : 0 < forecastE d)
    (hu : 0 ≤ u) (huE : u ≤ forecastE d) (ha : 0 ≤ dualA d l)
    (hc : 0 ≤ dualC d l) : dualC d l / 2 - 1 ≤ lowQ d l u := by
  by_cases hue : u = forecastE d
  · subst u
    rw [lowQ, ite_eq_left rfl]
    linarith
  · have huLt : u < forecastE d := lt_of_le_of_ne huE hue
    rw [lowQ, ite_eq_right hue]
    apply le_min
    · linarith
    · have hA : 0 ≤ dualA d l * (u + d) / (2 * (forecastE d - u)) :=
        div_nonneg (mul_nonneg ha (by linarith)) (by positivity)
      linarith

lemma forecastQ_le_half {d l x : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    forecastQ d l x ≤ dualC d l / 2 := by
  have hd0 : 0 < d := by linarith
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  by_cases hxzero : x = 0
  · subst x
    rw [forecastQ, ite_eq_left (le_refl 0)]
    linarith
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxzero)
    by_cases hxE : x ≤ forecastE d
    · have hq : forecastQ d l x = lowQ d l x := by
        simp [forecastQ, not_le_of_gt hxpos, hxE]
      rw [hq]
      exact lowQ_le_half d l x
    · by_cases hxd : x < d
      · have hq : forecastQ d l x = 0 := by
          simp [forecastQ, not_le_of_gt hxpos, hxE, hxd]
        rw [hq]
        linarith
      · rw [forecastQ_of_high hd hxpos hx1 (le_of_not_gt hxd)]
        have hlow := sub_half_le_lowQ (d := d) (l := l) (u := x - d) hd0 he
          (by linarith) (by unfold forecastE; linarith) ha hc
        linarith

lemma forecast_ratio_mono_of_le {d u v : ℝ} (hd : 0 < d) (he : 0 < forecastE d)
    (_hu : 0 ≤ u) (huv : u ≤ v) (hv : v < forecastE d) :
    (u + d) / (2 * (forecastE d - u)) ≤
      (v + d) / (2 * (forecastE d - v)) := by
  have huE : u < forecastE d := huv.trans_lt hv
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * (forecastE d - u))
    (by positivity : 0 < 2 * (forecastE d - v))]
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ forecastE d + d by positivity)]

lemma lowQ_mono {d l u v : ℝ} (hd : 0 < d) (he : 0 < forecastE d)
    (ha : 0 ≤ dualA d l) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ forecastE d) :
    lowQ d l u ≤ lowQ d l v := by
  by_cases hvE : v = forecastE d
  · subst v
    conv_rhs => rw [lowQ, ite_eq_left rfl]
    exact lowQ_le_half d l u
  · have hvLt : v < forecastE d := lt_of_le_of_ne hv hvE
    have huLt : u < forecastE d := huv.trans_lt hvLt
    rw [lowQ, ite_eq_right (ne_of_lt huLt), lowQ, ite_eq_right hvE]
    apply min_le_min (le_refl _)
    have hratio := forecast_ratio_mono_of_le (d := d) (u := u) (v := v) hd he hu huv hvLt
    have h := mul_le_mul_of_nonneg_left hratio ha
    convert add_le_add_left h (dualC d l - 1) using 1 <;> ring

lemma dual_false_disagreement_ordered {d l X Y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (_hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hYX : Y ≤ X) (hgap : d ≤ X - Y) :
    1 ≤ dualC d l - forecastQ d l X - forecastQ d l Y := by
  have hd0 : 0 < d := by linarith
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  have hXpos : 0 < X := by linarith
  have hdX : d ≤ X := by linarith
  have hYe : Y ≤ forecastE d := by
    unfold forecastE
    linarith
  have hYd : Y ≤ X - d := by linarith
  have hXd0 : 0 ≤ X - d := by linarith
  have hXd : X - d ≤ forecastE d := by
    unfold forecastE
    linarith
  have hQX : forecastQ d l X = dualC d l - 1 - lowQ d l (X - d) :=
    forecastQ_of_high hd hXpos hX1 hdX
  have hQY : forecastQ d l Y ≤ lowQ d l (X - d) := by
    by_cases hYzero : Y = 0
    · subst Y
      rw [forecastQ, ite_eq_left (le_refl 0)]
      exact lowQ_nonneg hd hd1 hXd0 hXd ha hc hbound
    · have hYpos : 0 < Y := lt_of_le_of_ne hY0 (Ne.symm hYzero)
      have hq : forecastQ d l Y = lowQ d l Y := by
        simp [forecastQ, not_le_of_gt hYpos, hYe]
      rw [hq]
      exact lowQ_mono (d := d) (l := l) (u := Y) (v := X - d) hd0 he ha hY0 hYd hXd
  rw [hQX]
  linarith

lemma dual_false_of_disagreement {d l X Y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hgap : d ≤ |X - Y|) :
    (if d ≤ |X - Y| then 1 else 0) ≤
      dualA d l * General.outcome false + dualC d l * (1 - General.outcome false) +
        (General.outcome false - X) * forecastF d l X +
          (General.outcome false - Y) * forecastF d l Y := by
  rw [ite_eq_left hgap, dual_outcome_false]
  rcases le_total Y X with hYX | hXY
  · have hgap' : d ≤ X - Y := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hYX)] at hgap
    exact dual_false_disagreement_ordered hd hd1 ha hc hbound hX0 hX1 hY0 hY1 hYX hgap'
  · have hgap' : d ≤ Y - X := by
      rw [abs_of_nonpos (sub_nonpos.mpr hXY)] at hgap
      linarith
    have h := dual_false_disagreement_ordered (X := Y) (Y := X) hd hd1 ha hc hbound
      hY0 hY1 hX0 hX1 hXY hgap'
    linarith

lemma dual_false_of_no_disagreement {d l X Y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hgap : ¬d ≤ |X - Y|) :
    (if d ≤ |X - Y| then 1 else 0) ≤
      dualA d l * General.outcome false + dualC d l * (1 - General.outcome false) +
        (General.outcome false - X) * forecastF d l X +
          (General.outcome false - Y) * forecastF d l Y := by
  rw [ite_eq_right hgap, dual_outcome_false]
  have hX := forecastQ_le_half hd hd1 ha hc hX0 hX1
  have hY := forecastQ_le_half hd hd1 ha hc hY0 hY1
  linarith

lemma dual_true_of_no_disagreement {d l X Y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hgap : ¬d ≤ |X - Y|) :
    (if d ≤ |X - Y| then 1 else 0) ≤
      dualA d l * General.outcome true + dualC d l * (1 - General.outcome true) +
        (General.outcome true - X) * forecastF d l X +
          (General.outcome true - Y) * forecastF d l Y := by
  rw [ite_eq_right hgap, dual_outcome_true]
  have hX := neg_dualA_div_two_le_forecastR hd hd1 ha hc hbound hX0 hX1
  have hY := neg_dualA_div_two_le_forecastR hd hd1 ha hc hbound hY0 hY1
  linarith

end

end KiwiLean.S0512
