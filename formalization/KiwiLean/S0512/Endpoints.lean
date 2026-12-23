module

public import KiwiLean.S0512.Threshold

@[expose] public section

namespace KiwiLean.S0512

open scoped BigOperators

noncomputable section

variable {Ω : Type*} [Fintype Ω]

lemma forecast_ne_one_of_calibrated {mass : Ω → ℝ} {B : Ω → Bool} {X : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω) (hcal : General.PointCalibrated mass B X)
    {ω : Ω} (hB : B ω = false) (hm : mass ω ≠ 0) : X ω ≠ 1 := by
  have href := pointCalibrated_reflectB hcal
  have hne := General.forecast_ne_zero_of_calibrated (mass := mass)
    (B := reflectB B) (X := reflectForecast X) hmass href (ω := ω)
    (by simp [reflectB, hB]) hm
  intro hX
  apply hne
  simp [reflectForecast, hX]

lemma bool_eq_false_of_forecast_zero {mass : Ω → ℝ} {B : Ω → Bool} {X : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω) (hcal : General.PointCalibrated mass B X)
    {ω : Ω} (hm : mass ω ≠ 0) (hX : X ω = 0) : B ω = false := by
  cases hB : B ω with
  | false => rfl
  | true => exact False.elim ((General.forecast_ne_zero_of_calibrated hmass hcal hB hm) hX)

lemma bool_eq_true_of_forecast_one {mass : Ω → ℝ} {B : Ω → Bool} {X : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω) (hcal : General.PointCalibrated mass B X)
    {ω : Ω} (hm : mass ω ≠ 0) (hX : X ω = 1) : B ω = true := by
  cases hB : B ω with
  | false => exact False.elim ((forecast_ne_one_of_calibrated hmass hcal hB hm) hX)
  | true => rfl

lemma not_disagreement_one_of_support {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    {ω : Ω} (hm : mass ω ≠ 0) : ¬1 ≤ |X ω - Y ω| := by
  intro h
  have hpair : (X ω = 0 ∧ Y ω = 1) ∨ (X ω = 1 ∧ Y ω = 0) := by
    rcases le_total (X ω) (Y ω) with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
      left
      constructor <;> linarith [hX0 ω, hY1 ω]
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h
      right
      constructor <;> linarith [hX1 ω, hY0 ω]
  rcases hpair with ⟨hXzero, hYone⟩ | ⟨hXone, hYzero⟩
  · have hfalse := bool_eq_false_of_forecast_zero hmass hX hm hXzero
    have htrue := bool_eq_true_of_forecast_one hmass hY hm hYone
    rw [hfalse] at htrue
    contradiction
  · have htrue := bool_eq_true_of_forecast_one hmass hX hm hXone
    have hfalse := bool_eq_false_of_forecast_zero hmass hY hm hYzero
    rw [htrue] at hfalse
    contradiction

lemma disagreement_one_eq_zero {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y 1 = 0 := by
  classical
  unfold General.disagreement General.expectation
  apply Finset.sum_eq_zero
  intro ω _
  by_cases hm : mass ω = 0
  · simp [hm]
  · have h := not_disagreement_one_of_support hmass hX hY hX0 hX1 hY0 hY1 hm
    simp [h]

def bernoulliMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

def bernoulliB (b : Bool) : Bool := b

def constantForecast (p : ℝ) (_ : Bool) : ℝ := p

lemma bernoulliMass_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliMass p b := by
  cases b <;> simp [bernoulliMass] <;> linarith

lemma bernoulliMass_total (p : ℝ) :
    General.expectation (bernoulliMass p) (fun _ ↦ 1) = 1 := by
  unfold General.expectation
  rw [sum_bool_real]
  simp [bernoulliMass]

lemma bernoulliPrior (p : ℝ) :
    General.prior (bernoulliMass p) bernoulliB = p := by
  unfold General.prior General.expectation
  rw [sum_bool_real]
  simp [bernoulliMass, bernoulliB, General.outcome]

lemma pointCalibrated_constant (p : ℝ) :
    General.PointCalibrated (bernoulliMass p) bernoulliB (constantForecast p) := by
  classical
  apply General.pointCalibrated_of_product
  intro x
  by_cases h : x = p
  · subst x
    rw [sum_bool_real, sum_bool_real]
    simp [bernoulliMass, bernoulliB, constantForecast, General.outcome]
  · have h' : p ≠ x := Ne.symm h
    rw [sum_bool_real, sum_bool_real]
    simp [constantForecast, h']

def constantFiniteLaw {d p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hd : 0 < d) :
    FiniteAttainingLaw d p 0 := by
  have hd' : ¬d ≤ 0 := not_le_of_gt hd
  exact
    { Ω := Bool
      mass := bernoulliMass p
      B := bernoulliB
      X := constantForecast p
      Y := constantForecast p
      mass_nonneg := bernoulliMass_nonneg hp0 hp1
      mass_total := bernoulliMass_total p
      calibratedX := pointCalibrated_constant p
      calibratedY := pointCalibrated_constant p
      prior_eq := bernoulliPrior p
      disagreement_eq := by
        unfold General.disagreement General.expectation
        apply Finset.sum_eq_zero
        intro ω _
        simp [constantForecast, hd']
      X_nonneg := by intro ω; simp [constantForecast, hp0]
      X_le_one := by intro ω; simp [constantForecast, hp1]
      Y_nonneg := by intro ω; simp [constantForecast, hp0]
      Y_le_one := by intro ω; simp [constantForecast, hp1] }

def halfF (x : ℝ) : ℝ := if x = 0 then 0 else if 1 / 2 ≤ x then -1 / x else 0

lemma halfQ (x : ℝ) : x * halfF x = if 1 / 2 ≤ x then -1 else 0 := by
  by_cases h0 : x = 0
  · subst x
    norm_num [halfF]
  · by_cases hx : 1 / 2 ≤ x
    · simp only [halfF, h0, hx, ↓reduceIte]
      field_simp [h0]
    · simp only [halfF, h0, hx, ↓reduceIte, mul_zero]

lemma halfR (x : ℝ) : (1 - x) * halfF x = if 1 / 2 ≤ x then -((1 - x) / x) else 0 := by
  by_cases h0 : x = 0
  · subst x
    norm_num [halfF]
  · by_cases hx : 1 / 2 ≤ x
    · simp only [halfF, h0, hx, ↓reduceIte]
      field_simp [h0]
    · simp only [halfF, h0, hx, ↓reduceIte, mul_zero]

lemma neg_one_le_halfR {x : ℝ} :
    -1 ≤ (1 - x) * halfF x := by
  rw [halfR]
  by_cases hx : 1 / 2 ≤ x
  · simp only [hx, ↓reduceIte]
    have hxpos : 0 < x := by linarith
    have hdiv : (1 - x) / x ≤ 1 := (div_le_one hxpos).mpr (by linarith)
    linarith
  · simp only [hx, ↓reduceIte]
    norm_num

lemma half_dual_false {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (if 1 / 2 ≤ |x - y| then (1 : ℝ) else 0) ≤
      (0 - x) * halfF x + (0 - y) * halfF y := by
  have hhigh : 1 / 2 ≤ |x - y| → 1 / 2 ≤ x ∨ 1 / 2 ≤ y := by
    intro h
    by_cases hx : 1 / 2 ≤ x
    · exact Or.inl hx
    · by_cases hy : 1 / 2 ≤ y
      · exact Or.inr hy
      · exfalso
        have hlt : |x - y| < 1 / 2 := by
          rw [abs_lt]
          constructor <;> linarith
        exact (not_le_of_gt hlt) h
  rw [show (0 - x) * halfF x + (0 - y) * halfF y =
    -(x * halfF x) - (y * halfF y) by ring]
  simp only [halfQ]
  by_cases hD : 1 / 2 ≤ |x - y|
  · rcases hhigh hD with hx | hy
    · by_cases hy : 1 / 2 ≤ y <;>
        simp only [hD, hx, hy, ↓reduceIte] <;> norm_num
    · by_cases hx : 1 / 2 ≤ x <;>
        simp only [hD, hx, hy, ↓reduceIte] <;> norm_num
  · by_cases hx : 1 / 2 ≤ x <;> by_cases hy : 1 / 2 ≤ y <;>
      simp only [hD, hx, hy, ↓reduceIte] <;> norm_num

lemma half_dual_true {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (if 1 / 2 ≤ |x - y| then (1 : ℝ) else 0) ≤
      2 + (1 - x) * halfF x + (1 - y) * halfF y := by
  have hxr := neg_one_le_halfR (x := x)
  have hyr := neg_one_le_halfR (x := y)
  by_cases hD : 1 / 2 ≤ |x - y|
  · by_cases hx : 1 / 2 ≤ x
    · by_cases hy : 1 / 2 ≤ y
      · have hpair : (x = 1 / 2 ∧ y = 1) ∨ (x = 1 ∧ y = 1 / 2) := by
          rcases le_total x y with hxy | hyx
          · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hD
            left
            constructor <;> linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hD
            right
            constructor <;> linarith
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [halfF, hD]
      · simp only [halfR, hD, hx, hy, ↓reduceIte]
        simp only [halfR, hx, ↓reduceIte] at hxr
        simp only [halfR, hy, ↓reduceIte] at hyr
        linarith
    · by_cases hy : 1 / 2 ≤ y
      · simp only [halfR, hD, hx, hy, ↓reduceIte]
        simp only [halfR, hx, ↓reduceIte] at hxr
        simp only [halfR, hy, ↓reduceIte] at hyr
        linarith
      · exfalso
        have hlt : |x - y| < 1 / 2 := by
          rw [abs_lt]
          constructor <;> linarith
        exact (not_le_of_gt hlt) hD
  · simp only [hD, ↓reduceIte]
    linarith

lemma calibrated_half_upper {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω) (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y (1 / 2) ≤ 2 * General.prior mass B := by
  classical
  have hpoint : ∀ ω, (if 1 / 2 ≤ |X ω - Y ω| then (1 : ℝ) else 0) ≤
      2 * General.outcome (B ω) + 0 * (1 - General.outcome (B ω)) +
        (General.outcome (B ω) - X ω) * halfF (X ω) +
        (General.outcome (B ω) - Y ω) * halfF (Y ω) := by
    intro ω
    cases hB : B ω
    · simpa [General.outcome, hB] using
        (half_dual_false (hX0 ω) (hY0 ω))
    · simpa [General.outcome, hB] using
        (half_dual_true (hX0 ω) (hX1 ω) (hY0 ω) (hY1 ω))
  have h := General.expectation_dual_bound (mass := mass) (B := B) (X := X) (Y := Y)
    (f := halfF) (g := halfF) (a := 2) (c := 0) (d := 1 / 2)
    hmass hmass1 hX hY hpoint
  simpa using h

lemma calibrated_half_upper_min {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ}
    (hmass : ∀ ω, 0 ≤ mass ω) (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y (1 / 2) ≤
      2 * min (General.prior mass B) (1 - General.prior mass B) := by
  have h₁ := calibrated_half_upper hmass hmass1 hX hY hX0 hX1 hY0 hY1
  have h₂ := calibrated_half_upper (mass := mass) (B := reflectB B)
    (X := reflectForecast X) (Y := reflectForecast Y) hmass hmass1
    (pointCalibrated_reflectB hX) (pointCalibrated_reflectB hY)
    (reflectForecast_nonneg hX1) (reflectForecast_le_one hX0)
    (reflectForecast_nonneg hY1) (reflectForecast_le_one hY0)
  rw [disagreement_reflectForecast, prior_reflectB_eq_one_sub hmass1] at h₂
  rcases le_total (General.prior mass B) (1 - General.prior mass B) with h | h
  · rw [min_eq_left h]
    exact h₁
  · rw [min_eq_right h]
    exact h₂

lemma pointCalibrated_outcome (p : ℝ) :
    General.PointCalibrated (bernoulliMass p) bernoulliB (fun b ↦ General.outcome b) := by
  classical
  apply General.pointCalibrated_of_product
  intro x
  by_cases h0 : x = 0
  · subst x
    rw [sum_bool_real, sum_bool_real]
    simp [bernoulliMass, bernoulliB, General.outcome]
  · by_cases h1 : x = 1
    · subst x
      rw [sum_bool_real, sum_bool_real]
      simp [bernoulliMass, bernoulliB, General.outcome]
    · have h0' : (0 : ℝ) ≠ x := Ne.symm h0
      have h1' : (1 : ℝ) ≠ x := Ne.symm h1
      rw [sum_bool_real, sum_bool_real]
      simp [General.outcome, h0', h1']

def halfBaseFiniteLaw : FiniteAttainingLaw (1 / 2) (1 / 2) 1 := by
  exact
    { Ω := Bool
      mass := bernoulliMass (1 / 2)
      B := bernoulliB
      X := fun b ↦ General.outcome b
      Y := constantForecast (1 / 2)
      mass_nonneg := bernoulliMass_nonneg (by norm_num) (by norm_num)
      mass_total := bernoulliMass_total _
      calibratedX := pointCalibrated_outcome _
      calibratedY := pointCalibrated_constant _
      prior_eq := bernoulliPrior _
      disagreement_eq := by
        norm_num [General.disagreement, General.expectation, sum_bool_real,
          bernoulliMass, bernoulliB, General.outcome, constantForecast, abs]
      X_nonneg := by intro b; cases b <;> simp [General.outcome]
      X_le_one := by intro b; cases b <;> simp [General.outcome]
      Y_nonneg := by intro b; simp [constantForecast]
      Y_le_one := by intro b; norm_num [constantForecast] }

def halfFiniteLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    FiniteAttainingLaw (1 / 2) p (2 * p) := by
  let zero : FiniteAttainingLaw (1 / 2) 0 0 :=
    constantFiniteLaw (by norm_num) (by norm_num) (by norm_num)
  have hm := halfBaseFiniteLaw.mix zero (2 * p) (by linarith) (by linarith)
  have hprior : 2 * p * (1 / 2) + (1 - 2 * p) * 0 = p := by ring
  have hdis : 2 * p * 1 + (1 - 2 * p) * 0 = 2 * p := by ring
  rw [hprior, hdis] at hm
  exact hm

def oneFiniteLaw {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteAttainingLaw 1 p 0 :=
  constantFiniteLaw hp0 hp1 (by norm_num)

end

end KiwiLean.S0512
