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

def uncappedLowQ (d l u : ℝ) : ℝ :=
  dualC d l - 1 + dualA d l * (u + d) / (2 * (forecastE d - u))

lemma lowQ_eq_min_uncapped {d l u : ℝ} (hu : u ≠ forecastE d) :
    lowQ d l u = min (dualC d l / 2) (uncappedLowQ d l u) := by
  rw [lowQ, ite_eq_right hu]
  rfl

lemma uncappedLowQ_zero_nonneg {d l : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l) :
    0 ≤ uncappedLowQ d l 0 := by
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  have h := lowQ_nonneg (d := d) (l := l) (u := 0) hd hd1 (le_refl 0) (by linarith) ha hc hbound
  have hzero : (0 : ℝ) ≠ forecastE d := by linarith
  rw [lowQ_eq_min_uncapped hzero] at h
  rcases le_total (dualC d l / 2) (uncappedLowQ d l 0) with hle | hle
  · rw [min_eq_left hle] at h
    linarith
  · rw [min_eq_right hle] at h
    exact h

lemma uncappedLowQ_eq_add {d l y : ℝ} (_hd : 1 / 2 < d) (hd1 : d < 1)
    (_hy : 0 < y) (hyE : y < forecastE d) :
    uncappedLowQ d l y = uncappedLowQ d l 0 +
      dualA d l * y / (2 * forecastE d * (forecastE d - y)) := by
  have he0 : 1 - d ≠ 0 := by linarith
  have hey0 : 1 - d - y ≠ 0 := by
    unfold forecastE at hyE
    linarith
  unfold uncappedLowQ forecastE
  field_simp [he0, hey0]
  ring

lemma lowQ_eq_uncapped_of_lt {d l y : ℝ} (hy : y ≠ forecastE d)
    (hlt : lowQ d l y < dualC d l / 2) :
    lowQ d l y = uncappedLowQ d l y ∧ uncappedLowQ d l y < dualC d l / 2 := by
  rw [lowQ_eq_min_uncapped hy] at hlt ⊢
  have hU : uncappedLowQ d l y < dualC d l / 2 := by
    by_contra! h
    have hm : dualC d l / 2 ≤ min (dualC d l / 2) (uncappedLowQ d l y) :=
      le_min (le_refl _) h
    linarith
  exact ⟨min_eq_right hU.le, hU⟩

lemma uncapped_ratio_bound {A e y : ℝ} (ha : 0 ≤ A) (he : 0 < e)
    (he1 : e ≤ 1) (hy : 0 < y) (hyE : y < e) :
    A / (2 * e ^ 2) ≤ (A * y / (2 * e * (e - y))) * ((1 - y) / y) := by
  have hey : 0 < e - y := sub_pos.mpr hyE
  field_simp [he.ne', hy.ne', hey.ne']
  nlinarith [mul_nonneg (mul_nonneg ha he.le)
    (mul_nonneg hy.le (sub_nonneg.mpr he1))]

lemma forecastR_low_uncapped_lower {d l y : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (hy : 0 < y) (hyE : y < forecastE d) (hlt : lowQ d l y < dualC d l / 2) :
    dualA d l / (2 * forecastE d ^ 2) ≤ forecastR d l y := by
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  have he1 : forecastE d ≤ 1 := by
    unfold forecastE
    linarith
  obtain ⟨hq, hU⟩ := lowQ_eq_uncapped_of_lt (ne_of_lt hyE) hlt
  have hQ : forecastQ d l y = lowQ d l y := by
    simp [forecastQ, not_le_of_gt hy, hyE.le]
  have hU0 := uncappedLowQ_zero_nonneg hd hd1 ha hc hbound
  have hAdd := uncappedLowQ_eq_add (l := l) hd hd1 hy hyE
  have hterm : 0 ≤ dualA d l * y / (2 * forecastE d * (forecastE d - y)) :=
    div_nonneg (mul_nonneg ha hy.le) (by positivity)
  have hLower : dualA d l * y / (2 * forecastE d * (forecastE d - y)) ≤
      uncappedLowQ d l y := by
    rw [hAdd]
    linarith
  have hR : forecastR d l y = (1 - y) / y * uncappedLowQ d l y := by
    rw [forecastR, forecastF, ite_eq_right hy.ne', hQ, hq]
    ring
  rw [hR]
  have hy1 : y ≤ 1 := hyE.le.trans he1
  have hmul : (dualA d l * y / (2 * forecastE d * (forecastE d - y))) * ((1 - y) / y) ≤
      uncappedLowQ d l y * ((1 - y) / y) :=
    mul_le_mul_of_nonneg_right hLower (div_nonneg (by linarith) hy.le)
  have hratio := uncapped_ratio_bound (A := dualA d l) (e := forecastE d) (y := y)
    ha he he1 hy hyE
  calc
    dualA d l / (2 * forecastE d ^ 2) ≤
        (dualA d l * y / (2 * forecastE d * (forecastE d - y))) * ((1 - y) / y) := hratio
    _ ≤ uncappedLowQ d l y * ((1 - y) / y) := hmul
    _ = (1 - y) / y * uncappedLowQ d l y := by ring

lemma uncapped_disagreement_arithmetic {A d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (had : d ≤ A) : 1 ≤ A / 2 + A / (2 * (forecastE d) ^ 2) := by
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  have heHalf : forecastE d < 1 / 2 := by
    unfold forecastE
    linarith
  have hA : 1 / 2 < A := by linarith
  have hden : 0 < 2 * forecastE d ^ 2 := by positivity
  have hfrac : 1 < A / (2 * forecastE d ^ 2) := by
    rw [lt_div_iff₀ hden]
    have hsquare : forecastE d ^ 2 < (1 / 2 : ℝ) ^ 2 := by
      exact (sq_lt_sq₀ he.le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr heHalf
    nlinarith
  have hA0 : 0 ≤ A / 2 := by linarith
  linarith

lemma dual_true_disagreement_uncapped_ordered {d l X Y : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (had : d ≤ dualA d l) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY1 : Y ≤ 1)
    (hYX : Y ≤ X) (hgap : d ≤ X - Y) (hYpos : 0 < Y)
    (hlt : lowQ d l Y < dualC d l / 2) :
    1 ≤ dualA d l + forecastR d l X + forecastR d l Y := by
  have hYe : Y ≤ forecastE d := by
    unfold forecastE
    linarith
  have hYne : Y ≠ forecastE d := by
    intro h
    subst Y
    rw [lowQ, ite_eq_left rfl] at hlt
    exact (lt_irrefl _ hlt)
  have hYlt : Y < forecastE d := lt_of_le_of_ne hYe hYne
  have hXlower := neg_dualA_div_two_le_forecastR hd hd1 ha hc hbound hX0 hX1
  have hYlower := forecastR_low_uncapped_lower hd hd1 ha hc hbound hYpos hYlt hlt
  have harith := uncapped_disagreement_arithmetic (A := dualA d l) (d := d) hd hd1 had
  linarith

lemma forecastR_high_one {d l : ℝ} (ha : 0 ≤ dualA d l) :
    forecastR d l 1 = max ((dualC d l / 2 - 1) * (1 - 1) / 1) (-dualA d l / 2) := by
  have h : -dualA d l / 2 ≤ 0 := by linarith
  simp [forecastR, max_eq_left h]

lemma forecastR_high_of_le {d l x : ℝ} (hd : 1 / 2 < d) (ha : 0 ≤ dualA d l)
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hdx : d ≤ x) :
    forecastR d l x = max ((dualC d l / 2 - 1) * (1 - x) / x) (-dualA d l / 2) := by
  by_cases hx : x = 1
  · subst x
    exact forecastR_high_one ha
  · exact forecastR_high hd hx0 (lt_of_le_of_ne hx1 hx) hdx

lemma one_sub_div_anti {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hxz : x ≤ z) :
    (1 - z) / z ≤ (1 - x) / x := by
  rw [div_le_div_iff₀ hz hx]
  nlinarith

lemma capped_high_lower {d l X Y : ℝ} (hd : 1 / 2 < d) (ha : 0 ≤ dualA d l)
    (hc1 : dualC d l ≤ 1) (hX0 : 0 < X) (hX1 : X ≤ 1) (hdX : d ≤ X)
    (hY0 : 0 < Y) (hYd : Y + d ≤ X) :
    (dualC d l / 2 - 1) * (1 - Y - d) / (Y + d) ≤ forecastR d l X := by
  have hYd0 : 0 < Y + d := by linarith [show 0 < d by linarith]
  have hratio : (1 - X) / X ≤ (1 - (Y + d)) / (Y + d) :=
    one_sub_div_anti hYd0 hX0 hYd
  have hcoef : dualC d l / 2 - 1 ≤ 0 := by linarith
  have hmul := mul_le_mul_of_nonpos_left hratio hcoef
  have hX := forecastR_high_of_le hd ha hX0 hX1 hdX
  have hmax : (dualC d l / 2 - 1) * (1 - X) / X ≤ forecastR d l X := by
    rw [hX]
    exact le_max_left _ _
  have hmul' : (dualC d l / 2 - 1) * (1 - (Y + d)) / (Y + d) ≤
      (dualC d l / 2 - 1) * (1 - X) / X := by
    convert hmul using 1
    all_goals ring
  have hfinal := hmul'.trans hmax
  convert hfinal using 1
  all_goals ring

lemma forecastR_low_of_eq_half {d l y : ℝ} (hy : 0 < y) (hyE : y ≤ forecastE d)
    (hcap : lowQ d l y = dualC d l / 2) :
    forecastR d l y = (dualC d l / 2) * (1 - y) / y := by
  have hQ : forecastQ d l y = lowQ d l y := by
    simp [forecastQ, not_le_of_gt hy, hyE]
  rw [forecastR, forecastF, ite_eq_right hy.ne', hQ, hcap]
  ring

lemma dual_true_disagreement_capped_ordered {d l X Y : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (ha : 0 ≤ dualA d l)
    (hc1 : dualC d l ≤ 1) (hM : 0 < denom d l)
    (_hX0 : 0 ≤ X) (hX1 : X ≤ 1) (_hY1 : Y ≤ 1)
    (_hYX : Y ≤ X) (hgap : d ≤ X - Y) (hYpos : 0 < Y)
    (hcap : lowQ d l Y = dualC d l / 2) :
    1 ≤ dualA d l + forecastR d l X + forecastR d l Y := by
  have hd0 : 0 < d := by linarith
  have hXpos : 0 < X := by linarith
  have hdX : d ≤ X := by linarith
  have hYd : Y + d ≤ X := by linarith
  have hYe : Y ≤ forecastE d := by
    unfold forecastE
    linarith
  have hRX := capped_high_lower (d := d) (l := l) (X := X) (Y := Y)
    hd ha hc1 hXpos hX1 hdX hYpos hYd
  have hRY := forecastR_low_of_eq_half (d := d) (l := l) hYpos hYe hcap
  have hid := capped_dual_identity (d := d) (l := l) (y := Y) hYpos.ne'
    (by positivity : Y + d ≠ 0) hM.ne'
  have hnum : 0 ≤ d * (Y - l) ^ 2 / (denom d l * Y * (Y + d)) :=
    div_nonneg (mul_nonneg hd0.le (sq_nonneg _)) (by positivity)
  rw [hRY]
  linarith

lemma dual_true_disagreement_ordered {d l X Y : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (had : d ≤ dualA d l) (hc1 : dualC d l ≤ 1) (hM : 0 < denom d l)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY1 : Y ≤ 1)
    (hYX : Y ≤ X) (hgap : d ≤ X - Y) (hYpos : 0 < Y) :
    1 ≤ dualA d l + forecastR d l X + forecastR d l Y := by
  by_cases hcap : lowQ d l Y = dualC d l / 2
  · exact dual_true_disagreement_capped_ordered hd hd1 ha hc1 hM hX0 hX1 hY1 hYX hgap hYpos hcap
  · have hlt : lowQ d l Y < dualC d l / 2 :=
      lt_of_le_of_ne (lowQ_le_half d l Y) hcap
    exact dual_true_disagreement_uncapped_ordered hd hd1 ha hc hbound had hX0 hX1 hY1 hYX hgap hYpos hlt

lemma dual_true_of_disagreement {d l X Y : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (had : d ≤ dualA d l) (hc1 : dualC d l ≤ 1) (hM : 0 < denom d l)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hXne : X ≠ 0) (hYne : Y ≠ 0) (hgap : d ≤ |X - Y|) :
    (if d ≤ |X - Y| then 1 else 0) ≤
      dualA d l * General.outcome true + dualC d l * (1 - General.outcome true) +
        (General.outcome true - X) * forecastF d l X +
          (General.outcome true - Y) * forecastF d l Y := by
  rw [ite_eq_left hgap, dual_outcome_true]
  have hXpos : 0 < X := lt_of_le_of_ne hX0 (Ne.symm hXne)
  have hYpos : 0 < Y := lt_of_le_of_ne hY0 (Ne.symm hYne)
  rcases le_total Y X with hYX | hXY
  · have hgap' : d ≤ X - Y := by
      rwa [abs_of_nonneg (sub_nonneg.mpr hYX)] at hgap
    exact dual_true_disagreement_ordered hd hd1 ha hc hbound had hc1 hM
      hX0 hX1 hY1 hYX hgap' hYpos
  · have hgap' : d ≤ Y - X := by
      rw [abs_of_nonpos (sub_nonpos.mpr hXY)] at hgap
      linarith
    have h := dual_true_disagreement_ordered (X := Y) (Y := X) hd hd1 ha hc hbound had hc1 hM
      hY0 hY1 hX1 hXY hgap' hXpos
    linarith

lemma dual_pointwise {d l X Y : ℝ} (B : Bool)
    (hd : 1 / 2 < d) (hd1 : d < 1) (ha : 0 ≤ dualA d l) (hc : 0 ≤ dualC d l)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (had : d ≤ dualA d l) (hc1 : dualC d l ≤ 1) (hM : 0 < denom d l)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hsupport : B = true → X ≠ 0 ∧ Y ≠ 0) :
    (if d ≤ |X - Y| then 1 else 0) ≤
      dualA d l * General.outcome B + dualC d l * (1 - General.outcome B) +
        (General.outcome B - X) * forecastF d l X +
          (General.outcome B - Y) * forecastF d l Y := by
  cases B with
  | false =>
      by_cases hgap : d ≤ |X - Y|
      · exact dual_false_of_disagreement hd hd1 ha hc hbound hX0 hX1 hY0 hY1 hgap
      · exact dual_false_of_no_disagreement hd hd1 ha hc hX0 hX1 hY0 hY1 hgap
  | true =>
      obtain ⟨hXne, hYne⟩ := hsupport rfl
      by_cases hgap : d ≤ |X - Y|
      · exact dual_true_of_disagreement hd hd1 ha hc hbound had hc1 hM
          hX0 hX1 hY0 hY1 hXne hYne hgap
      · exact dual_true_of_no_disagreement hd hd1 ha hc hbound hX0 hX1 hY0 hY1 hgap

lemma dual_parameter_facts {d l : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hl : 0 ≤ l) (hlE : l ≤ forecastE d) :
    0 < denom d l ∧ d ≤ dualA d l ∧ 0 ≤ dualC d l ∧ dualC d l ≤ 1 := by
  have hd0 : 0 < d := by linarith
  have hh : high d l ≤ 1 := by
    unfold high
    unfold forecastE at hlE
    linarith
  have hh0 : 0 < high d l := by
    unfold high
    linarith
  have hM : 0 < denom d l := by
    have hsquare : 0 < high d l ^ 2 := sq_pos_of_pos hh0
    unfold denom
    linarith [sq_nonneg l]
  have hhighSq : high d l ^ 2 ≤ 1 := (sq_le_one_iff₀ hh0.le).mpr hh
  have hAD : d ≤ dualA d l := by
    have hdh : d * high d l ^ 2 ≤ d := by
      have h := mul_le_mul_of_nonneg_left hhighSq hd0.le
      simpa using h
    have hdl : d * l ^ 2 ≤ 2 * l ^ 2 := by
      exact mul_le_mul_of_nonneg_right (show d ≤ 2 by linarith) (sq_nonneg l)
    rw [dualA, le_div_iff₀ hM]
    unfold denom
    nlinarith
  have hC0 : 0 ≤ dualC d l := div_nonneg (by positivity) hM.le
  have hC1 : dualC d l ≤ 1 := by
    rw [dualC, div_le_one hM]
    have hs : l ^ 2 ≤ high d l ^ 2 :=
      (sq_le_sq₀ hl (by unfold high; linarith)).mpr (by unfold high; linarith)
    unfold denom
    nlinarith
  exact ⟨hM, hAD, hC0, hC1⟩

lemma dual_pointwise_of_domain {d l X Y : ℝ} (B : Bool)
    (hd : 1 / 2 < d) (hd1 : d < 1) (hl : 0 ≤ l) (hlE : l ≤ forecastE d)
    (hbound : 2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hsupport : B = true → X ≠ 0 ∧ Y ≠ 0) :
    (if d ≤ |X - Y| then 1 else 0) ≤
      dualA d l * General.outcome B + dualC d l * (1 - General.outcome B) +
        (General.outcome B - X) * forecastF d l X +
          (General.outcome B - Y) * forecastF d l Y := by
  obtain ⟨hM, had, hc0, hc1⟩ := dual_parameter_facts hd hd1 hl hlE
  have ha0 : 0 ≤ dualA d l := (by linarith : 0 ≤ d).trans had
  exact dual_pointwise B hd hd1 ha0 hc0 hbound had hc1 hM hX0 hX1 hY0 hY1 hsupport

end

end KiwiLean.S0512
