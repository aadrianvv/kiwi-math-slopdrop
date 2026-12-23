module

public import KiwiLean.S0512.FiniteLaw
public import KiwiLean.S0512.General
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace KiwiLean.S0512

open scoped BigOperators

noncomputable section

abbrev LawAtom := ForecastAtom × Bool

def lawMass (d l : ℝ) (ω : LawAtom) : ℝ := atomMass d l ω.1 ω.2

def lawB (ω : LawAtom) : Bool := ω.2

def lawX (d l : ℝ) (ω : LawAtom) : ℝ := forecastX d l ω.1

def lawY (d l : ℝ) (ω : LawAtom) : ℝ := forecastY d l ω.1

lemma lawMass_nonneg {d l : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d)
    (hh : 0 < high d l) (hh1 : high d l ≤ 1) (ω : LawAtom) :
    0 ≤ lawMass d l ω :=
  atomMass_nonneg hl hd hh hh1 ω.1 ω.2

lemma lawMass_total {d l : ℝ} (hh : high d l ≠ 0)
    (hlh : l + high d l ≠ 0) :
    General.expectation (lawMass d l) (fun _ ↦ 1) = 1 := by
  unfold General.expectation lawMass
  rw [Fintype.sum_prod_type]
  simpa using atomMass_total (d := d) (l := l) hh hlh

lemma lawPrior {d l : ℝ} :
    General.prior (lawMass d l) lawB = pairPrior d l := by
  unfold General.prior General.expectation lawMass lawB
  rw [Fintype.sum_prod_type]
  simpa [General.outcome, outcomeIndicator] using
    (atomMass_prior (d := d) (l := l))

lemma lawCalibratedX {d l : ℝ} (hd : d ≠ 0) (hh : high d l ≠ 0)
    (hlh : l + high d l ≠ 0) :
    General.PointCalibrated (lawMass d l) lawB (lawX d l) := by
  classical
  apply General.pointCalibrated_of_product
  intro x
  have h := calibrated_forecastX (d := d) (l := l) (x := x) hd hh hlh
  unfold Calibrated forecastMass at h
  simp only [lawMass, lawB, lawX, General.outcome, outcomeIndicator] at *
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  calc
    _ = ∑ b, (if b = true then (1 : ℝ) else 0) *
        ∑ a, if forecastX d l a = x then atomMass d l a b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : forecastX d l a = x <;> cases b <;> simp [ha]
    _ = _ := h

lemma lawCalibratedY {d l : ℝ} (hd : d ≠ 0) (hh : high d l ≠ 0)
    (hlh : l + high d l ≠ 0) :
    General.PointCalibrated (lawMass d l) lawB (lawY d l) := by
  classical
  apply General.pointCalibrated_of_product
  intro x
  have h := calibrated_forecastY (d := d) (l := l) (x := x) hd hh hlh
  unfold Calibrated forecastMass at h
  simp only [lawMass, lawB, lawY, General.outcome, outcomeIndicator] at *
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  calc
    _ = ∑ b, (if b = true then (1 : ℝ) else 0) *
        ∑ a, if forecastY d l a = x then atomMass d l a b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : forecastY d l a = x <;> cases b <;> simp [ha]
    _ = _ := h

lemma lawDisagreement {d l : ℝ} :
    General.disagreement (lawMass d l) (lawX d l) (lawY d l) d =
      disagreementMass d l := by
  classical
  unfold General.disagreement General.expectation lawMass lawX lawY
    disagreementMass forecastX forecastY
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : d ≤ |(forecastPair d l a).1 - (forecastPair d l a).2|
  · simp [h]
  · simp [h]

end

end KiwiLean.S0512
