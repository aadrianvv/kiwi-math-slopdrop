module

public import KiwiLean.S0512.Dual
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KiwiLean.S0512

open scoped BigOperators

noncomputable section

inductive ForecastAtom where
  | lowHigh
  | highLow
  | lowLow
  deriving DecidableEq

open ForecastAtom

def forecastAtomEquivFin : Fin 3 ≃ ForecastAtom where
  toFun i := if i = 0 then lowHigh else if i = 1 then highLow else lowLow
  invFun a := match a with
    | lowHigh => 0
    | highLow => 1
    | lowLow => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv a := by cases a <;> rfl

instance : Fintype ForecastAtom := Fintype.ofEquiv (Fin 3) forecastAtomEquivFin

def forecastPair (d l : ℝ) : ForecastAtom → ℝ × ℝ
  | lowHigh => (l, high d l)
  | highLow => (high d l, l)
  | lowLow => (l, l)

def atomMass (d l : ℝ) : ForecastAtom → Bool → ℝ
  | lowHigh, true => pairPrior d l / 2
  | lowHigh, false => pairPrior d l / (2 * high d l) * (1 - high d l)
  | highLow, true => pairPrior d l / 2
  | highLow, false => pairPrior d l / (2 * high d l) * (1 - high d l)
  | lowLow, true => 0
  | lowLow, false => 1 - pairPrior d l / high d l

def outcomeIndicator (b : Bool) : ℝ := if b then 1 else 0

theorem forecastAtom_univ :
    (Finset.univ : Finset ForecastAtom) = {lowHigh, highLow, lowLow} := by
  ext a
  cases a <;> simp

theorem sum_bool_real (f : Bool → ℝ) : (∑ b, f b) = f false + f true := by
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide +kernel]
  simp

theorem pairPrior_nonneg {d l : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    0 ≤ pairPrior d l := by
  have hh : 0 ≤ high d l := by unfold high; linarith
  have hden : 0 ≤ l + high d l := by unfold high; linarith
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl) hh) hden

theorem pairPrior_div_high_le_one {d l : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (hh : 0 < high d l) :
    pairPrior d l / high d l ≤ 1 := by
  have hden : 0 < l + high d l := by unfold high at *; linarith
  have heq : pairPrior d l / high d l = 2 * l / (l + high d l) := by
    unfold pairPrior
    field_simp [hh.ne', hden.ne']
  rw [heq, div_le_one hden]
  unfold high
  linarith

theorem atomMass_nonneg {d l : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (hh : 0 < high d l) (hh1 : high d l ≤ 1) (a : ForecastAtom) (b : Bool) :
    0 ≤ atomMass d l a b := by
  have hp : 0 ≤ pairPrior d l := pairPrior_nonneg hl hd
  have hdiv0 : 0 ≤ pairPrior d l / high d l := div_nonneg hp hh.le
  have hdiv1 : pairPrior d l / high d l ≤ 1 := pairPrior_div_high_le_one hl hd hh
  cases a <;> cases b <;> simp [atomMass] <;> first | positivity | linarith

theorem atomMass_total {d l : ℝ} (hh : high d l ≠ 0)
    (hlh : l + high d l ≠ 0) :
    (∑ a, ∑ b, atomMass d l a b) = 1 := by
  rw [forecastAtom_univ]
  simp [atomMass, pairPrior]
  field_simp [hh, hlh]
  ring

theorem atomMass_prior {d l : ℝ} :
    (∑ a, ∑ b, outcomeIndicator b * atomMass d l a b) = pairPrior d l := by
  rw [forecastAtom_univ]
  simp [atomMass, outcomeIndicator]

def forecastX (d l : ℝ) (a : ForecastAtom) : ℝ := (forecastPair d l a).1

def forecastY (d l : ℝ) (a : ForecastAtom) : ℝ := (forecastPair d l a).2

def forecastMass (d l : ℝ) (f : ForecastAtom → ℝ) (x : ℝ) (b : Bool) : ℝ :=
  ∑ a, if f a = x then atomMass d l a b else 0

def Calibrated (d l : ℝ) (f : ForecastAtom → ℝ) (x : ℝ) : Prop :=
  (∑ b, outcomeIndicator b * forecastMass d l f x b) =
    x * ∑ b, forecastMass d l f x b

theorem calibrated_forecastX {d l x : ℝ} (hd : d ≠ 0)
    (hh : high d l ≠ 0) (hlh : l + high d l ≠ 0) :
    Calibrated d l (forecastX d l) x := by
  have hne : high d l ≠ l := by
    intro h
    apply hd
    unfold high at h
    linarith
  have hne' : l ≠ high d l := Ne.symm hne
  unfold Calibrated forecastMass
  by_cases hxl : x = l
  · subst x
    rw [forecastAtom_univ]
    simp [forecastX, forecastPair, atomMass, outcomeIndicator, hne]
    unfold pairPrior
    field_simp [hh, hlh]
    ring
  by_cases hxh : x = high d l
  · subst x
    rw [forecastAtom_univ]
    simp [forecastX, forecastPair, atomMass, outcomeIndicator, hne']
    unfold pairPrior
    field_simp [hh, hlh]
    ring
  have hxl' : l ≠ x := Ne.symm hxl
  have hxh' : high d l ≠ x := Ne.symm hxh
  rw [forecastAtom_univ]
  simp [forecastX, forecastPair, hxl', hxh', outcomeIndicator]

theorem calibrated_forecastY {d l x : ℝ} (hd : d ≠ 0)
    (hh : high d l ≠ 0) (hlh : l + high d l ≠ 0) :
    Calibrated d l (forecastY d l) x := by
  have hne : high d l ≠ l := by
    intro h
    apply hd
    unfold high at h
    linarith
  have hne' : l ≠ high d l := Ne.symm hne
  unfold Calibrated forecastMass
  by_cases hxl : x = l
  · subst x
    rw [forecastAtom_univ]
    simp [forecastY, forecastPair, atomMass, outcomeIndicator, hne]
    unfold pairPrior
    field_simp [hh, hlh]
    ring
  by_cases hxh : x = high d l
  · subst x
    rw [forecastAtom_univ]
    simp [forecastY, forecastPair, atomMass, outcomeIndicator, hne']
    unfold pairPrior
    field_simp [hh, hlh]
    ring
  have hxl' : l ≠ x := Ne.symm hxl
  have hxh' : high d l ≠ x := Ne.symm hxh
  rw [forecastAtom_univ]
  simp [forecastY, forecastPair, hxl', hxh', outcomeIndicator]

def disagreementMass (d l : ℝ) : ℝ :=
  ∑ a, if d ≤ |(forecastPair d l a).1 - (forecastPair d l a).2| then
    ∑ b, atomMass d l a b else 0

theorem disagreementMass_eq {d l : ℝ} (hd : 0 < d) (hh : high d l ≠ 0) :
    disagreementMass d l = pairPrior d l / high d l := by
  have hdiff₁ : l - high d l = -d := by unfold high; ring
  have hdiff₂ : high d l - l = d := by unfold high; ring
  rw [disagreementMass, forecastAtom_univ]
  simp [forecastPair, hdiff₁, hdiff₂, abs_of_pos hd, not_le_of_gt hd, atomMass]
  field_simp [hh]
  ring

theorem finite_law_dual_eq {d l : ℝ} (hd : 0 < d) (hh : high d l ≠ 0)
    (hlh : l + high d l ≠ 0) (hM : denom d l ≠ 0) :
    dualA d l * pairPrior d l + dualC d l * (1 - pairPrior d l) =
      disagreementMass d l := by
  rw [disagreementMass_eq hd hh]
  exact pairPrior_dual_eq hh hlh hM

theorem finite_law_spec {d l : ℝ} (hl : 0 ≤ l) (hd : 0 < d)
    (hh : 0 < high d l) (hh1 : high d l ≤ 1)
    (hlh : l + high d l ≠ 0) (hM : denom d l ≠ 0) :
    (∀ a b, 0 ≤ atomMass d l a b) ∧
      (∑ a, ∑ b, atomMass d l a b) = 1 ∧
      (∑ a, ∑ b, outcomeIndicator b * atomMass d l a b) = pairPrior d l ∧
      (∀ x, Calibrated d l (forecastX d l) x) ∧
      (∀ x, Calibrated d l (forecastY d l) x) ∧
      disagreementMass d l = pairPrior d l / high d l ∧
      dualA d l * pairPrior d l + dualC d l * (1 - pairPrior d l) =
        disagreementMass d l := by
  exact ⟨fun a b => atomMass_nonneg hl hd.le hh hh1 a b,
    atomMass_total hh.ne' hlh, atomMass_prior,
    fun x => calibrated_forecastX hd.ne' hh.ne' hlh (x := x),
    fun x => calibrated_forecastY hd.ne' hh.ne' hlh (x := x),
    disagreementMass_eq hd hh.ne', finite_law_dual_eq hd hh.ne' hlh hM⟩

end

end KiwiLean.S0512
