module

public import KiwiLean.Audit1_1Core
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Exact partial fractions for the index-one and index-two rational factors
in the normalized Andrews–El Bachraoui series. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open PowerSeries

/-- The rational factor multiplying the square of the triangular series at index 1. -/
noncomputable def R1 : ℚ⟦X⟧ :=
  (1-X)^2 * ((1-X^2)⁻¹)^2 * (1-X^4)⁻¹

/-- The rational factor multiplying the square of the triangular series at index 2. -/
noncomputable def R2 : ℚ⟦X⟧ :=
  (1-X)^2 * (1-X^3)^2 * ((1-X^2)⁻¹)^2 * ((1-X^4)⁻¹)^2 * (1-X^6)⁻¹

theorem rSeries_one_eq_R1 : rSeries 1 = R1 := by
  simp only [rSeries, geom, R1, Nat.reduceMul, Nat.reduceAdd, pow_one]
  ring

theorem rSeries_two_eq_R2 : rSeries 2 = R2 := by
  simp only [rSeries, geom, R2, Nat.reduceMul, Nat.reduceAdd, pow_one]
  ring

def p1 (h : ℕ) : ℚ := (h:ℚ)^2/8 + 3*(h:ℚ)/4 + 15/16

def p2 (h : ℕ) : ℚ :=
  (h:ℚ)^4/576 + 5*(h:ℚ)^3/144 + 71*(h:ℚ)^2/288 + 35*(h:ℚ)/48 + 2551/3456

/-- The real part of the fourth-root-of-unity phase, in rational coordinates. -/
def phaseI (h : ℕ) : ℚ := if 2 ∣ h then (-1:ℚ)^(h/2) else 0

theorem phaseI_eq_complex_re (h : ℕ) : (phaseI h : ℝ) = (Complex.I^h).re := by
  unfold phaseI
  split_ifs with hh
  · have ht : h = 2*(h/2) := by omega
    have he : Complex.I^h = (-1:ℂ)^(h/2) :=
      (congrArg (Complex.I ^ ·) ht).trans (by rw [pow_mul, Complex.I_sq])
    rw [he]
    have hq : ((-1:ℂ)^(h/2)) = (((-1:ℝ)^(h/2) : ℝ):ℂ) := by simp [Complex.ofReal_pow]
    rw [hq, Complex.ofReal_re]
    simp only [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
  · have ht : h = 2*(h/2)+1 := by omega
    have he : Complex.I^h = (-1:ℂ)^(h/2)*Complex.I :=
      (congrArg (Complex.I ^ ·) ht).trans (by rw [pow_add, pow_mul, Complex.I_sq, pow_one])
    rw [he, Complex.mul_I_re]
    have hq : ((-1:ℂ)^(h/2)) = (((-1:ℝ)^(h/2) : ℝ):ℂ) := by simp [Complex.ofReal_pow]
    rw [hq, Complex.ofReal_im, neg_zero, Rat.cast_zero]

private noncomputable def plusPow (d : ℕ) : ℚ⟦X⟧ :=
  rescale (-1 : ℚ) (invOneSubPow ℚ d).val

private theorem plusPow_mul (d : ℕ) : plusPow d * (1+X)^d = 1 := by
  have h : (invOneSubPow ℚ d).val * (1-X)^d = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℚ d).val_inv
  have he := congrArg (rescale (-1 : ℚ)) h
  simpa [plusPow, map_mul, map_pow, map_sub, rescale_neg_one_X, sub_neg_eq_add] using he

private theorem coeff_plusPow (d h : ℕ) :
    coeff h (plusPow (d+1)) = (-1:ℚ)^h * ((d+h).choose d : ℚ) := by
  simp [plusPow, invOneSubPow_val_succ_eq_mk_add_choose]

private noncomputable def evenPlus (d : ℕ) : ℚ⟦X⟧ :=
  (plusPow d).subst (X^2 : ℚ⟦X⟧)

private theorem evenPlus_mul (d : ℕ) : evenPlus d * (1+X^2)^d = 1 := by
  have hX : HasSubst (X^2 : ℚ⟦X⟧) := .X_pow (by decide)
  have he := congrArg (substAlgHom hX : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧) (plusPow_mul d)
  rw [map_mul, map_pow, map_add, map_one, coe_substAlgHom, subst_X hX] at he
  exact he

private theorem coeff_evenPlus (d h : ℕ) :
    coeff h (evenPlus (d+1)) = if 2 ∣ h then (-1:ℚ)^(h/2) * ((d+h/2).choose d : ℚ) else 0 := by
  rw [evenPlus, coeff_subst_X_pow (by decide : (2:ℕ) ≠ 0), coeff_plusPow]
  simp

private theorem inv_geom_mul (d : ℕ) (hd : d ≠ 0) :
    (1-X^d : ℚ⟦X⟧)⁻¹ * (1-X^d) = 1 := geom_mul_factor (Nat.pos_of_ne_zero hd)

private noncomputable def sixthPole : ℚ⟦X⟧ :=
  (1+X)*(1-X^3)*(1-X^6)⁻¹

private theorem sixthPole_mul : sixthPole * (1-X+X^2) = 1 := by
  calc
    _ = (1-X^6)⁻¹ * (1-X^6) := by unfold sixthPole; ring
    _ = _ := inv_geom_mul 6 (by decide)

private noncomputable def scaledPart1 : ℚ⟦X⟧ :=
  -(4*X)*evenPlus 1 + 5*plusPow 1 + 6*plusPow 2 + 4*plusPow 3 + (1-X)⁻¹

private noncomputable def scaledPart2 : ℚ⟦X⟧ :=
  -(256*(X+1))*sixthPole + (648-432*X)*evenPlus 1 + 432*evenPlus 2 +
  81*(1-X)⁻¹ + 769*plusPow 1 + 714*plusPow 2 + 564*plusPow 3 +
  360*plusPow 4 + 144*plusPow 5

private theorem cancel_common {a b D E : ℚ⟦X⟧} (h : a*b = 1) (he : D = b*E) : a*D = E := by
  rw [he, ← mul_assoc, h, one_mul]

private theorem scaledPart1_mul :
    scaledPart1 * ((1-X)*(1+X)^3*(1+X^2)) = 16 := by
  let D : ℚ⟦X⟧ := (1-X)*(1+X)^3*(1+X^2)
  have hI : evenPlus 1 * D = (1-X)*(1+X)^3 :=
    cancel_common (evenPlus_mul 1) (by dsimp [D]; ring)
  have hP : (1-X)⁻¹ * D = (1+X)^3*(1+X^2) :=
    cancel_common (by simpa only [pow_one] using inv_geom_mul 1 (by decide)) (by dsimp [D]; ring)
  have hA : plusPow 1 * D = (1-X)*(1+X)^2*(1+X^2) :=
    cancel_common (plusPow_mul 1) (by dsimp [D]; ring)
  have hB : plusPow 2 * D = (1-X)*(1+X)*(1+X^2) :=
    cancel_common (plusPow_mul 2) (by dsimp [D]; ring)
  have hC : plusPow 3 * D = (1-X)*(1+X^2) :=
    cancel_common (plusPow_mul 3) (by dsimp [D]; ring)
  change scaledPart1 * D = 16
  calc
    _ = -(4*X)*(evenPlus 1*D) + 5*(plusPow 1*D) + 6*(plusPow 2*D) +
        4*(plusPow 3*D) + (1-X)⁻¹ * D := by unfold scaledPart1; ring
    _ = _ := by rw [hI,hA,hB,hC,hP]; ring

private theorem scaledPart2_mul :
    scaledPart2 * ((1-X)*(1+X)^5*(1+X^2)^2*(1-X+X^2)) = 3456*(1+X+X^2) := by
  let E : ℚ⟦X⟧ := (1-X)*(1+X^2)^2*(1-X+X^2)
  let D : ℚ⟦X⟧ := (1-X)*(1+X)^5*(1+X^2)^2*(1-X+X^2)
  have hS : sixthPole*D = (1-X)*(1+X)^5*(1+X^2)^2 :=
    cancel_common sixthPole_mul (by dsimp [D]; ring)
  have hI : evenPlus 1*D = (1-X)*(1+X)^5*(1+X^2)*(1-X+X^2) :=
    cancel_common (evenPlus_mul 1) (by dsimp [D]; ring)
  have hI' : evenPlus 2*D = (1-X)*(1+X)^5*(1-X+X^2) :=
    cancel_common (evenPlus_mul 2) (by dsimp [D]; ring)
  have hP : (1-X)⁻¹*D = (1+X)^5*(1+X^2)^2*(1-X+X^2) :=
    cancel_common (by simpa only [pow_one] using inv_geom_mul 1 (by decide)) (by dsimp [D]; ring)
  have hA : plusPow 1*D = E*(1+X)^4 := cancel_common (plusPow_mul 1) (by dsimp [E,D]; ring)
  have hB : plusPow 2*D = E*(1+X)^3 := cancel_common (plusPow_mul 2) (by dsimp [E,D]; ring)
  have hC : plusPow 3*D = E*(1+X)^2 := cancel_common (plusPow_mul 3) (by dsimp [E,D]; ring)
  have hD : plusPow 4*D = E*(1+X) := cancel_common (plusPow_mul 4) (by dsimp [E,D]; ring)
  have hE : plusPow 5*D = E := cancel_common (plusPow_mul 5) (by dsimp [E,D]; ring)
  change scaledPart2 * D = _
  calc
    _ = -(256*(X+1))*(sixthPole*D) + (648-432*X)*(evenPlus 1*D) +
        432*(evenPlus 2*D) + 81*((1-X)⁻¹*D) + 769*(plusPow 1*D) +
        714*(plusPow 2*D) + 564*(plusPow 3*D) + 360*(plusPow 4*D) + 144*(plusPow 5*D) := by
      unfold scaledPart2
      ring
    _ = _ := by rw [hS,hI,hI',hP,hA,hB,hC,hD,hE]; dsimp [E]; ring

private theorem R1_mul :
    R1 * ((1-X^2)^2 * (1-X^4)) = (1-X)^2 := by
  calc
    _ = (1-X (R := ℚ))^2 * ((1-X^2)⁻¹*(1-X^2))^2 * ((1-X^4)⁻¹*(1-X^4)) := by unfold R1; ring
    _ = _ := by rw [inv_geom_mul 2 (by decide), inv_geom_mul 4 (by decide)]; simp

private theorem R2_mul :
    R2 * ((1-X^2)^2 * (1-X^4)^2 * (1-X^6)) = (1-X)^2 * (1-X^3)^2 := by
  calc
    _ = (1-X (R := ℚ))^2*(1-X^3)^2 * ((1-X^2)⁻¹*(1-X^2))^2 *
        ((1-X^4)⁻¹*(1-X^4))^2 * ((1-X^6)⁻¹*(1-X^6)) := by unfold R2; ring
    _ = _ := by
      rw [inv_geom_mul 2 (by decide), inv_geom_mul 4 (by decide), inv_geom_mul 6 (by decide)]
      simp

private theorem scaled_R1 : 16*R1 = scaledPart1 := by
  let D : ℚ⟦X⟧ := (1-X^2)^2 * (1-X^4)
  have hD : D ≠ 0 := fun h => by simpa [D] using congrArg (constantCoeff (R := ℚ)) h
  apply mul_right_cancel₀ hD
  rw [mul_assoc, R1_mul]
  have he : D = ((1-X)*(1+X)^3*(1+X^2)) * (1-X)^2 := by dsimp [D]; ring
  rw [he, ← mul_assoc scaledPart1, scaledPart1_mul]

private theorem scaled_R2 : 3456*R2 = scaledPart2 := by
  let D : ℚ⟦X⟧ := (1-X^2)^2 * (1-X^4)^2 * (1-X^6)
  have hD : D ≠ 0 := by
    intro h
    simpa [D] using congrArg (constantCoeff (R := ℚ)) h
  apply mul_right_cancel₀ hD
  rw [mul_assoc, R2_mul]
  have he : D = ((1-X)*(1+X)^5*(1+X^2)^2*(1-X+X^2)) * ((1-X)^4*(1+X+X^2)) := by
    dsimp [D]
    ring
  rw [he, ← mul_assoc scaledPart2, scaledPart2_mul]
  ring

/-- Shift the coefficients of a series by one place. -/
def shiftCoeff (f : ℕ → ℚ) (h : ℕ) : ℚ := if h = 0 then 0 else f (h-1)

private theorem coeff_X_mul (A : ℚ⟦X⟧) (h : ℕ) :
    coeff h (X*A) = shiftCoeff (fun j => coeff j A) h := by
  cases h <;> simp [shiftCoeff]

private theorem coeff_evenPlus_one (h : ℕ) : coeff h (evenPlus 1) = phaseI h := by
  rw [show (1:ℕ) = 0+1 by decide, coeff_evenPlus]
  simp [phaseI]

private theorem coeff_evenPlus_two (h : ℕ) :
    coeff h (evenPlus 2) = ((h:ℚ)+2)*phaseI h/2 := by
  rw [show (2:ℕ) = 1+1 by decide, coeff_evenPlus]
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, phaseI]
  split_ifs with hh
  · have ht : h = 2*(h/2) := by omega
    have ht' : (h:ℚ) = 2*((h/2:ℕ):ℚ) := by exact_mod_cast ht
    rw [ht']
    ring
  · ring

/-- Coefficients of the reciprocal of (1-X+X^2). -/
def sixthCoeff (h : ℕ) : ℚ :=
  if h%6 = 0 ∨ h%6 = 1 then 1 else if h%6 = 3 ∨ h%6 = 4 then -1 else 0

private theorem coeff_sixthPole (h : ℕ) : coeff h sixthPole = sixthCoeff h := by
  let G : ℚ⟦X⟧ := (1-X^6)⁻¹
  have he : sixthPole = G + X*G - X^3*G - X^4*G := by dsimp [sixthPole,G]; ring
  have hG (i : ℕ) : coeff i G = if 6 ∣ i then 1 else 0 := coeff_geom (by decide : 0 < 6) i
  rw [he, map_sub, map_sub, map_add, coeff_X_mul, coeff_X_pow_mul', coeff_X_pow_mul', hG]
  simp only [shiftCoeff, hG]
  by_cases hl : h < 4
  · interval_cases h <;> norm_num [sixthCoeff]
  · have hd0 : 6 ∣ h ↔ h%6=0 := Nat.dvd_iff_mod_eq_zero
    have hd1 : 6 ∣ h-1 ↔ h%6=1 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hd3 : 6 ∣ h-3 ↔ h%6=3 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hd4 : 6 ∣ h-4 ↔ h%6=4 := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    simp only [ite_eq_right (by omega : h ≠ 0), ite_eq_left (by omega : 3 ≤ h),
      ite_eq_left (by omega : 4 ≤ h), hd0, hd1, hd3, hd4]
    have hmod : h%6 < 6 := Nat.mod_lt _ (by decide)
    interval_cases hm : h%6 <;> norm_num [sixthCoeff, hm]

/-- The non-alternating coefficients of the first rational factor. -/
def remainder1 (h : ℕ) : ℚ := -(shiftCoeff phaseI h)/4 + 1/16

/-- The bounded simple-pole terms of the second rational factor. -/
def remainder2 (h : ℕ) : ℚ :=
  -2*(sixthCoeff h + shiftCoeff sixthCoeff h)/27 +
    (3*phaseI h - 2*shiftCoeff phaseI h)/16 + 3/128

private theorem coeff_onePole (h : ℕ) : coeff h ((1-X : ℚ⟦X⟧)⁻¹) = 1 := by
  simpa only [geom, pow_one, one_dvd, ite_true] using coeff_geom (by decide : 0 < 1) h

private theorem choose_two (h : ℕ) :
    ((2+h).choose 2 : ℚ) = ((h:ℚ)+1)*((h:ℚ)+2)/2 := by
  have he := Nat.descFactorial_eq_factorial_mul_choose (2+h) 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    show 2+h-1 = h+1 by omega, Nat.sub_zero] at he
  have he' := congrArg (fun k : ℕ => (k:ℚ)) he
  norm_num [Nat.factorial] at he'
  linarith

private theorem choose_three (h : ℕ) :
    ((3+h).choose 3 : ℚ) = ((h:ℚ)+1)*((h:ℚ)+2)*((h:ℚ)+3)/6 := by
  have he := Nat.descFactorial_eq_factorial_mul_choose (3+h) 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    show 3+h-2 = h+1 by omega, show 3+h-1 = h+2 by omega, Nat.sub_zero] at he
  have he' := congrArg (fun k : ℕ => (k:ℚ)) he
  norm_num [Nat.factorial] at he'
  linarith

private theorem choose_four (h : ℕ) :
    ((4+h).choose 4 : ℚ) =
      ((h:ℚ)+1)*((h:ℚ)+2)*((h:ℚ)+3)*((h:ℚ)+4)/24 := by
  have he := Nat.descFactorial_eq_factorial_mul_choose (4+h) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one,
    show 4+h-3 = h+1 by omega, show 4+h-2 = h+2 by omega, show 4+h-1 = h+3 by omega,
    Nat.sub_zero] at he
  have he' := congrArg (fun k : ℕ => (k:ℚ)) he
  norm_num [Nat.factorial] at he'
  linarith

/-- Exactly the first partial fraction decomposition at coefficient (h). -/
theorem coeff_R1 (h : ℕ) : coeff h R1 = (-1:ℚ)^h * p1 h + remainder1 h := by
  have he := congrArg (coeff (R := ℚ) h) scaled_R1
  have ha : coeff h (plusPow 1) = (-1:ℚ)^h := by simpa using coeff_plusPow 0 h
  have hb : coeff h (plusPow 2) = (-1:ℚ)^h * ((h:ℚ)+1) := by
    simpa [add_comm] using coeff_plusPow 1 h
  have hc : coeff h (plusPow 3) = (-1:ℚ)^h * (((h:ℚ)+1)*((h:ℚ)+2)/2) := by
    simpa only [choose_two] using coeff_plusPow 2 h
  simp only [scaledPart1, map_add, neg_mul, map_neg, mul_assoc, coeff_ofNat_mul, coeff_X_mul,
    coeff_evenPlus_one, ha, hb, hc, coeff_onePole] at he
  simp only [p1, remainder1]
  linear_combination he / 16

/-- Exactly the second partial fraction decomposition at coefficient (h).
The double poles at the two fourth roots of unity contribute a linear factor. -/
theorem coeff_R2 (h : ℕ) :
    coeff h R2 = (-1:ℚ)^h * p2 h + ((h:ℚ)+2)*phaseI h/16 + remainder2 h := by
  have he := congrArg (coeff (R := ℚ) h) scaled_R2
  have ha : coeff h (plusPow 1) = (-1:ℚ)^h := by simpa using coeff_plusPow 0 h
  have hb : coeff h (plusPow 2) = (-1:ℚ)^h * ((h:ℚ)+1) := by
    simpa [add_comm] using coeff_plusPow 1 h
  have hc : coeff h (plusPow 3) = (-1:ℚ)^h * (((h:ℚ)+1)*((h:ℚ)+2)/2) := by
    simpa only [choose_two] using coeff_plusPow 2 h
  have hd : coeff h (plusPow 4) = (-1:ℚ)^h * (((h:ℚ)+1)*((h:ℚ)+2)*((h:ℚ)+3)/6) := by
    simpa only [choose_three] using coeff_plusPow 3 h
  have hf : coeff h (plusPow 5) =
      (-1:ℚ)^h * (((h:ℚ)+1)*((h:ℚ)+2)*((h:ℚ)+3)*((h:ℚ)+4)/24) := by
    simpa only [choose_four] using coeff_plusPow 4 h
  simp only [scaledPart2, neg_mul, sub_mul, add_mul, map_add, map_sub, map_neg,
    mul_assoc, coeff_ofNat_mul, coeff_X_mul, one_mul, coeff_evenPlus_one, coeff_evenPlus_two,
    coeff_sixthPole, coeff_onePole, ha, hb, hc, hd, hf] at he
  simp only [p2, remainder2]
  linear_combination he / 3456

theorem abs_phaseI_le_one (h : ℕ) : |phaseI h| ≤ 1 := by
  unfold phaseI
  split_ifs <;> simp [abs_pow]

private theorem abs_sixthCoeff_le_one (h : ℕ) : |sixthCoeff h| ≤ 1 := by
  unfold sixthCoeff
  split_ifs <;> norm_num

private theorem abs_shiftCoeff_le_one {f : ℕ → ℚ} (hf : ∀ h, |f h| ≤ 1) (h : ℕ) :
    |shiftCoeff f h| ≤ 1 := by
  unfold shiftCoeff
  split_ifs <;> simp [hf]

theorem abs_remainder1_le (h : ℕ) : |remainder1 h| ≤ 5/16 := by
  have he := abs_add_le (-(shiftCoeff phaseI h)/4) (1/16:ℚ)
  have hp := abs_shiftCoeff_le_one abs_phaseI_le_one h
  simp only [abs_div, abs_neg] at he
  norm_num at he
  unfold remainder1
  linarith

private theorem abs_even_odd_term_le (h : ℕ) :
    |3*phaseI h - 2*shiftCoeff phaseI h| ≤ 3 := by
  cases h with
  | zero => norm_num [phaseI, shiftCoeff]
  | succ h =>
    by_cases he : 2 ∣ h
    · have ho : ¬ 2 ∣ h+1 := by omega
      norm_num [phaseI, shiftCoeff, he, ho, abs_mul, abs_pow]
    · have ho : 2 ∣ h+1 := by omega
      simp [phaseI, shiftCoeff, he, ho, abs_mul, abs_pow]

theorem abs_remainder2_le (h : ℕ) :
    |remainder2 h| ≤ 4/27+3/16+3/128 := by
  have hs := abs_sixthCoeff_le_one h
  have ht := abs_shiftCoeff_le_one abs_sixthCoeff_le_one h
  have hst := abs_add_le (sixthCoeff h) (shiftCoeff sixthCoeff h)
  have hi := abs_even_odd_term_le h
  have hab := abs_add_le (-2*(sixthCoeff h + shiftCoeff sixthCoeff h)/27)
    ((3*phaseI h - 2*shiftCoeff phaseI h)/16)
  have hc := abs_add_le
    (-2*(sixthCoeff h + shiftCoeff sixthCoeff h)/27 + (3*phaseI h - 2*shiftCoeff phaseI h)/16)
    (3/128:ℚ)
  simp only [abs_div, abs_mul, abs_neg] at hab
  norm_num at hab hc
  unfold remainder2
  rw [neg_mul]
  linarith

#print axioms coeff_R1
#print axioms coeff_R2
#print axioms phaseI_eq_complex_re
#print axioms abs_remainder1_le
#print axioms abs_remainder2_le

end KiwiLean.Audit1_1
