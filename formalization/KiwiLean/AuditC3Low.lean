module

public import KiwiLean.AuditC3Core

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact low-profile replay and the unbounded-degree inequality. -/

@[expose] public section
namespace KiwiLean.AuditC3

open Finset Polynomial MeasureTheory

/-- Integrate a rational polynomial from zero to a rational endpoint. -/
def exactPolyIntegral (t : ℚ) (p : ℚ[X]) : ℚ :=
  ∑ i ∈ p.support, p.coeff i * t^(i+1)/(i+1)

theorem exactPolyIntegral_eq (t : ℚ) (p : ℚ[X]) :
    (exactPolyIntegral t p : ℝ) =
      ∫ x in (0:ℝ)..(t:ℝ), p.eval₂ (Rat.castHom ℝ) x := by
  simp only [eval₂_eq_sum, Polynomial.sum_def]
  change _ = ∫ x in (0:ℝ)..(t:ℝ), ∑ i ∈ p.support, (p.coeff i:ℝ) * x^i
  rw [intervalIntegral.integral_finsetSum
    (f := fun i x => (p.coeff i:ℝ)*x^i) (fun i _ =>
      (by fun_prop : Continuous fun x : ℝ => (p.coeff i:ℝ)*x^i).intervalIntegrable _ _)]
  simp only [exactPolyIntegral, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : i+1 ≠ 0), sub_zero]
  ring

/-- The sharp constant as a rational number for exact arithmetic. -/
def sharpRat : ℚ := 81215/144144

@[simp] theorem sharpRat_cast : (sharpRat : ℝ) = sharp := by norm_num [sharpRat, sharp]

/-- The seven source thresholds and the zero threshold for all later profiles. -/
def threshold : ℕ → ℚ
  | 0 => 43658/100000
  | 1 => 49631/100000
  | 2 => 58619/100000
  | 3 => 65078/100000
  | 4 => 2/5
  | 5 => 1/5
  | 6 => 2/25
  | _ => 0

private theorem threshold_nonneg_lt {l : ℕ} (hl : l < 7) :
    0 ≤ threshold l ∧ threshold l < 2/3 := by
  interval_cases l <;> decide +kernel

private theorem threshold_eq_zero {l : ℕ} (hl : 7 ≤ l) : threshold l = 0 := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | l <;> first | omega | rfl

/-- The exact rational low-label probability for a single neighbor test. -/
noncomputable def lowRisk (l d : ℕ) : ℚ :=
  exactPolyIntegral (threshold l) ((1-X)^l * X^d)

/-- Maximum charge at a high-degree endpoint. -/
noncomputable def highRisk (d : ℕ) : ℚ :=
  (range 7).sup' (by simp) (fun l => lowRisk l d)

theorem lowRisk_eq (l d : ℕ) :
    (lowRisk l d : ℝ) = ∫ x in (0:ℝ)..(threshold l : ℝ), (1-x)^l*x^d := by
  rw [lowRisk, exactPolyIntegral_eq]
  simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X]

theorem lowRisk_le_highRisk (l d : ℕ) : lowRisk l d ≤ highRisk d := by
  by_cases hl : l < 7
  · exact Finset.le_sup' (fun l => lowRisk l d) (mem_range.mpr hl)
  · have h0 : lowRisk l d = 0 := by
      simp [lowRisk, threshold_eq_zero (by omega : 7 ≤ l), exactPolyIntegral]
    rw [h0]
    apply (show 0 ≤ lowRisk 0 d from ?_).trans (Finset.le_sup' (fun l => lowRisk l d) (by simp))
    suffices (0:ℝ) ≤ (lowRisk 0 d : ℝ) by exact_mod_cast this
    rw [lowRisk_eq]
    apply intervalIntegral.integral_nonneg (by norm_num [threshold])
    intro x hx
    exact mul_nonneg (by simp) (pow_nonneg hx.1 _)

theorem highRisk_nonneg (d : ℕ) : 0 ≤ highRisk d := by
  have h : lowRisk 7 d = 0 := by simp [lowRisk, threshold, exactPolyIntegral]
  exact h ▸ lowRisk_le_highRisk 7 d

theorem highRisk_le (d : ℕ) :
    highRisk d ≤ (2/3)^(d+1)/(d+1) := by
  unfold highRisk
  apply Finset.sup'_le
  intro l hl
  have ht := threshold_nonneg_lt (mem_range.mp hl)
  have h0 : (0:ℝ) ≤ (threshold l : ℝ) := by exact_mod_cast ht.1
  have h1 : (threshold l : ℝ) ≤ (2:ℝ)/3 := by
    have hc : (threshold l : ℝ) ≤ ((2/3 : ℚ):ℝ) := Rat.cast_le.mpr ht.2.le
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hc
  have hi : (lowRisk l d : ℝ) ≤ ((2:ℝ)/3)^(d+1)/((d:ℝ)+1) := by
    rw [lowRisk_eq]
    calc
      _ ≤ ∫ x in (0:ℝ)..(threshold l : ℝ), x^d := by
        apply intervalIntegral.integral_mono_on h0
          ((by fun_prop : Continuous fun x : ℝ => (1-x)^l*x^d).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x : ℝ => x^d).intervalIntegrable _ _)
        intro x hx
        have hxle : x ≤ 1 := hx.2.trans (h1.trans (by norm_num))
        have hlpow : (1-x)^l ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hxle) (sub_le_self 1 hx.1)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hlpow (pow_nonneg hx.1 d)
      _ ≤ _ := by
        rw [integral_pow, zero_pow (by omega : d+1 ≠ 0), sub_zero]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 _) (by positivity)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hi

/-- The source's antisymmetric edge charge. Only the finite low-to-high table
for strict degree pairs below forty is supplied externally. -/
noncomputable def degreePotential (table : ℕ → ℕ → ℚ) (d e : ℕ) : ℚ :=
  if 40 ≤ d then
    if 40 ≤ e then highRisk e - highRisk d else highRisk e
  else if 40 ≤ e then -highRisk d
  else if d < e then table d e else if e < d then -table e d else 0

theorem degreePotential_antisymm (table : ℕ → ℕ → ℚ) (d e : ℕ) :
    degreePotential table d e = -degreePotential table e d := by
  unfold degreePotential
  split_ifs <;> first | omega | ring

/-- Worst remaining tail after the low-label probability estimate. -/
def highTail (l : ℕ) : ℚ := (1-threshold l)^(l+1)/(l+1)

/-- The source's seven exact inequalities, extended by the affine bound for
every later leaf count. -/
theorem highRisk_numeric (l : ℕ) :
    (l:ℚ)/2 + l/(l+1) + highTail l + (2/3)^41 < sharpRat*(l+1) := by
  by_cases hl : l < 7
  · interval_cases l <;> decide +kernel
  · have h0 := threshold_eq_zero (by omega : 7 ≤ l)
    have h7 : (7:ℚ)/2 + 1 + (2/3)^41 < sharpRat*8 := by decide +kernel
    have hl7 : (7:ℚ) ≤ l := by exact_mod_cast (by omega : 7 ≤ l)
    have hsharp : (1:ℚ)/2 ≤ sharpRat := by norm_num [sharpRat]
    have hmul := mul_nonneg (sub_nonneg.mpr hsharp) (sub_nonneg.mpr hl7)
    have hd : ((l:ℚ)+1) ≠ 0 := by positivity
    have ht : (l:ℚ)/(l+1) + 1/(l+1) = 1 := by
      rw [← add_div, div_self hd]
    simp only [highTail, h0, sub_zero, one_pow]
    linarith

/-- Polynomial whose factors are the failures of the independent tests. -/
noncomputable def failPoly (es : List ℕ) : ℚ[X] :=
  (es.map (fun e => 1-X^e)).prod

theorem eval₂_failPoly (es : List ℕ) (x : ℝ) :
    (failPoly es).eval₂ (Rat.castHom ℝ) x = failProduct es x := by
  induction es with
  | nil => simp [failPoly, failProduct]
  | cons e es ih =>
      change ((1-X^e)*failPoly es).eval₂ (Rat.castHom ℝ) x = _
      rw [eval₂_mul, ih, eval₂_sub, eval₂_one, eval₂_pow, eval₂_X]
      rfl

/-- Exact rational group value for a list of envelope degrees. -/
noncomputable def exactGroupValue (d l : ℕ) (es : List ℕ) : ℚ :=
  (l:ℚ)/2+1-exactPolyIntegral 1 ((1-X)^l * failPoly es) +
    (if l = 0 then exactPolyIntegral 1 (X^d * failPoly (es.map (· - 1))) else 0)

theorem exactGroupValue_eq (d l : ℕ) (es : List ℕ) :
    (exactGroupValue d l es : ℝ) = groupValue d l es := by
  simp only [exactGroupValue, groupValue, Rat.cast_add, Rat.cast_sub, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, exactPolyIntegral_eq,
    eval₂_mul, eval₂_pow, eval₂_sub, eval₂_one, eval₂_X, eval₂_failPoly]
  split <;> simp [exactPolyIntegral_eq, eval₂_mul, eval₂_pow, eval₂_X, eval₂_failPoly]

/-- Code 41 represents degrees 11 through 39, while code 40 represents
all degrees at least forty. -/
def degreeCode (e : ℕ) : ℕ := if 40 ≤ e then 40 else if 11 ≤ e then 41 else e

/-- Smallest allowed actual degree represented by a low-profile code. -/
def envelopeDegree (c : ℕ) : ℕ := if c = 41 then 11 else c

/-- Exactly the alphabet in the finite replay. -/
def LowCode (c : ℕ) : Prop := (2 ≤ c ∧ c ≤ 10) ∨ c = 40 ∨ c = 41

theorem degreeCode_mem {e : ℕ} (he : 2 ≤ e) : LowCode (degreeCode e) := by
  unfold degreeCode LowCode
  split_ifs <;> omega

theorem envelopeDegree_le {e : ℕ} : envelopeDegree (degreeCode e) ≤ e := by
  unfold degreeCode envelopeDegree
  split_ifs <;> omega

theorem envelopeDegree_pos {e : ℕ} (he : 2 ≤ e) : 0 < envelopeDegree (degreeCode e) := by
  unfold degreeCode envelopeDegree
  split_ifs <;> omega

/-- Conservative charge for an envelope code. -/
noncomputable def lowCost (table : ℕ → ℕ → ℚ) (d c : ℕ) : ℚ :=
  if c = 41 then (Icc 11 39).inf' (by simp) (degreePotential table d)
  else degreePotential table d c

theorem lowCost_le (table : ℕ → ℕ → ℚ) {d e : ℕ} (hd : d ≤ 8) :
    lowCost table d (degreeCode e) ≤ degreePotential table d e := by
  unfold degreeCode
  split_ifs with h40 h11
  · simp [lowCost, degreePotential, show ¬ 40 ≤ d by omega, h40]
  · rw [lowCost, ite_eq_left rfl]
    exact Finset.inf'_le (degreePotential table d) (show e ∈ Icc 11 39 from
      mem_Icc.mpr ⟨h11, by omega⟩)
  · simp [lowCost, show e ≠ 41 by omega]

/-- Exact finite premise in the low-degree verifier. The sorted type list
represents one unordered profile, and the strictness condition excludes all
but the retained equality type. -/
def LowProfileCertificate (table : ℕ → ℕ → ℚ) : Prop :=
  ∀ d l (types : List ℕ), 2 ≤ d → d ≤ 8 → l < d → types.length = d-l →
    types.Pairwise (· ≤ ·) → (∀ c ∈ types, LowCode c) →
    let value := exactGroupValue d l (types.map envelopeDegree)
    let budget := sharpRat*(l+1)+(types.map (lowCost table d)).sum
    value ≤ budget ∧ (value = budget → d = 5 ∧ l = 3 ∧ types = [5,5])


private theorem pow_mem_unit {x : ℝ} (hx : x ∈ Set.Icc 0 1) (e : ℕ) :
    0 ≤ x^e ∧ x^e ≤ 1 := ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩

private theorem failProduct_mem_unit (es : List ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 ≤ failProduct es x ∧ failProduct es x ≤ 1 := by
  induction es with
  | nil => simp [failProduct]
  | cons e es ih =>
      change 0 ≤ (1-x^e)*failProduct es x ∧ (1-x^e)*failProduct es x ≤ 1
      have he := pow_mem_unit hx e
      exact ⟨mul_nonneg (sub_nonneg.mpr he.2) ih.1,
        by simpa only [one_mul] using mul_le_mul (sub_le_self 1 he.1) ih.2 ih.1 zero_le_one⟩

private theorem failProduct_shift_le (es : List ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    failProduct (es.map (· - 1)) x ≤ failProduct es x := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      change (1-x^(e-1))*failProduct (es.map (· - 1)) x ≤ (1-x^e)*failProduct es x
      exact mul_le_mul
        (sub_le_sub_left (pow_le_pow_of_le_one hx.1 hx.2 (Nat.sub_le e 1)) 1)
        ih (failProduct_mem_unit _ hx).1 (sub_nonneg.mpr (pow_mem_unit hx _).2)

private theorem one_sub_failProduct_le (es : List ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    1-failProduct es x ≤ (es.map (fun e => x^e)).sum := by
  induction es with
  | nil => simp [failProduct]
  | cons e es ih =>
      change 1-(1-x^e)*failProduct es x ≤ x^e + (es.map (fun e => x^e)).sum
      have h := mul_le_mul_of_nonneg_left (failProduct_mem_unit es hx).2 (pow_nonneg hx.1 e)
      nlinarith only [ih, h]

private theorem continuous_failProduct (es : List ℕ) : Continuous (failProduct es) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih =>
      exact (continuous_const.sub (continuous_id.pow e)).mul ih

private noncomputable def ownResidual (d l : ℕ) (es : List ℕ) (x : ℝ) : ℝ :=
  if l = 0 then x^d * failProduct (es.map (· - 1)) x else 0

private noncomputable def groupResidual (d l : ℕ) (es : List ℕ) (x : ℝ) : ℝ :=
  (1-x)^l*(1-failProduct es x) + ownResidual d l es x

private theorem continuous_ownResidual (d l : ℕ) (es : List ℕ) :
    Continuous (ownResidual d l es) := by
  change Continuous fun x : ℝ => if l = 0 then x^d*failProduct (es.map (· - 1)) x else 0
  by_cases hl : l = 0
  · simp only [ite_eq_left hl]
    exact (by fun_prop : Continuous fun x : ℝ => x^d).mul
      (continuous_failProduct (es.map (· - 1)))
  · simp only [ite_eq_right hl]
    exact continuous_const

private theorem continuous_groupResidual (d l : ℕ) (es : List ℕ) :
    Continuous (groupResidual d l es) :=
  ((continuous_const.sub continuous_id).pow l |>.mul
    (continuous_const.sub (continuous_failProduct es))).add (continuous_ownResidual d l es)

private theorem integral_one_sub_pow (a b : ℝ) (l : ℕ) :
    (∫ x in a..b, (1-x)^l) = ((1-a)^(l+1)-(1-b)^(l+1))/(l+1) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x^l), integral_pow]

private theorem groupValue_eq_residual (d l : ℕ) (es : List ℕ) :
    groupValue d l es = (l:ℝ)/2+l/(l+1)+(∫ x in (0:ℝ)..1, groupResidual d l es x) := by
  have hU : Continuous fun x : ℝ => (1-x)^l := (continuous_const.sub continuous_id).pow l
  have hP := continuous_failProduct es
  have hOwn : (∫ x in (0:ℝ)..1, ownResidual d l es x) =
      (if l = 0 then ∫ x in (0:ℝ)..1, x^d*failProduct (es.map (· - 1)) x else 0) := by
    by_cases hl : l = 0 <;> simp [ownResidual, hl]
  have hBase : (∫ x in (0:ℝ)..1, (1-x)^l) = 1/(l+1) := by
    rw [integral_one_sub_pow]
    simp [zero_pow (by omega : l+1 ≠ 0)]
  have hsum : (∫ x in (0:ℝ)..1, groupResidual d l es x) =
      (∫ x in (0:ℝ)..1, (1-x)^l*(1-failProduct es x)) +
        (∫ x in (0:ℝ)..1, ownResidual d l es x) :=
    intervalIntegral.integral_add
      (hU.mul (continuous_const.sub hP) |>.intervalIntegrable 0 1)
      ((continuous_ownResidual d l es).intervalIntegrable 0 1)
  have hdiff : (∫ x in (0:ℝ)..1, (1-x)^l*(1-failProduct es x)) =
      (∫ x in (0:ℝ)..1, (1-x)^l) - (∫ x in (0:ℝ)..1, (1-x)^l*failProduct es x) := by
    simp_rw [mul_sub, mul_one]
    exact intervalIntegral.integral_sub (hU.intervalIntegrable 0 1)
      ((hU.mul hP).intervalIntegrable 0 1)
  rw [groupValue, hsum, hdiff, hOwn, hBase]
  field_simp; ring


private theorem groupResidual_le_tail (d l : ℕ) (es : List ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) : groupResidual d l es x ≤ (1-x)^l := by
  have hU : 0 ≤ (1-x)^l := pow_nonneg (sub_nonneg.mpr hx.2) _
  have hP := failProduct_mem_unit es hx
  by_cases hl : l = 0
  · have hb := failProduct_shift_le es hx
    have hown : x^d * failProduct (es.map (· - 1)) x ≤ failProduct es x := by
      calc
        _ ≤ 1 * failProduct (es.map (· - 1)) x :=
          mul_le_mul_of_nonneg_right (pow_mem_unit hx d).2 (failProduct_mem_unit _ hx).1
        _ ≤ _ := by simpa only [one_mul] using hb
    simp only [groupResidual, ownResidual, hl, ite_true, pow_zero, one_mul]
    linarith
  · simp only [groupResidual, ownResidual, ite_eq_right hl, add_zero]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_self 1 hP.1) hU

private noncomputable def weightedNeighborSum (l : ℕ) (es : List ℕ) (x : ℝ) : ℝ :=
  (es.map (fun e => (1-x)^l*x^e)).sum

private theorem weightedNeighborSum_eq (l : ℕ) (es : List ℕ) (x : ℝ) :
    weightedNeighborSum l es x = (1-x)^l*(es.map (fun e => x^e)).sum := by
  induction es with
  | nil => simp [weightedNeighborSum]
  | cons e es ih =>
      change (1-x)^l*x^e+weightedNeighborSum l es x =
        (1-x)^l*(x^e+(es.map (fun e => x^e)).sum)
      rw [ih, mul_add]

private theorem continuous_weightedNeighborSum (l : ℕ) (es : List ℕ) :
    Continuous (weightedNeighborSum l es) := by
  induction es with
  | nil => exact continuous_const
  | cons e es ih =>
      exact (((continuous_const.sub continuous_id).pow l).mul (continuous_id.pow e)).add ih

private noncomputable def ownLowEnvelope (d l : ℕ) (x : ℝ) : ℝ :=
  if l = 0 then (1-x)^l*x^d else 0

private theorem continuous_ownLowEnvelope (d l : ℕ) : Continuous (ownLowEnvelope d l) := by
  change Continuous fun x : ℝ => if l = 0 then (1-x)^l*x^d else 0
  by_cases hl : l = 0
  · simp only [ite_eq_left hl]
    exact ((continuous_const.sub continuous_id).pow l).mul (continuous_id.pow d)
  · simp only [ite_eq_right hl]
    exact continuous_const

private theorem groupResidual_le_low (d l : ℕ) (es : List ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    groupResidual d l es x ≤ weightedNeighborSum l es x + ownLowEnvelope d l x := by
  unfold groupResidual
  have hU : 0 ≤ (1-x)^l := pow_nonneg (sub_nonneg.mpr hx.2) _
  rw [weightedNeighborSum_eq]
  apply add_le_add (mul_le_mul_of_nonneg_left (one_sub_failProduct_le es hx) hU)
  by_cases hl : l = 0
  · simp only [ownResidual, ownLowEnvelope, hl, ite_true, pow_zero, one_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (failProduct_mem_unit (es.map (· - 1)) hx).2 (pow_nonneg hx.1 d)
  · simp [ownResidual, ownLowEnvelope, hl]

private theorem integral_weightedNeighborSum (l : ℕ) (es : List ℕ) :
    (∫ x in (0:ℝ)..(threshold l:ℝ), weightedNeighborSum l es x) =
      ((es.map (lowRisk l)).sum : ℚ) := by
  induction es with
  | nil => simp [weightedNeighborSum]
  | cons e es ih =>
      change (∫ x in (0:ℝ)..(threshold l:ℝ), (1-x)^l*x^e + weightedNeighborSum l es x) =
        ((lowRisk l e + (es.map (lowRisk l)).sum : ℚ):ℝ)
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => (1-x)^l*x^e).intervalIntegrable _ _)
        ((continuous_weightedNeighborSum l es).intervalIntegrable _ _),
        ih, Rat.cast_add, lowRisk_eq]

private theorem integral_ownLowEnvelope (d l : ℕ) :
    (∫ x in (0:ℝ)..(threshold l:ℝ), ownLowEnvelope d l x) =
      ((if l=0 then lowRisk l d else 0 : ℚ):ℝ) := by
  by_cases hl : l = 0
  · simp [ownLowEnvelope, hl, lowRisk_eq]
  · simp [ownLowEnvelope, hl]

private theorem sum_lowRisk_le (l : ℕ) (es : List ℕ) :
    (es.map (lowRisk l)).sum ≤ (es.map highRisk).sum := by
  induction es with
  | nil => simp
  | cons e es ih => exact add_le_add (lowRisk_le_highRisk l e) ih

/-- A split at the rational source threshold bounds every high-degree
group by the baseline, a tail, and the sum of exact risk charges. -/
theorem groupValue_upper_split (d l : ℕ) (es : List ℕ) :
    groupValue d l es ≤ (l:ℝ)/2+l/(l+1)+(highTail l:ℝ)+
      ((es.map highRisk).sum:ℝ) + ((if l=0 then highRisk d else 0:ℚ):ℝ) := by
  let t : ℝ := (threshold l : ℝ)
  have ht : (0:ℝ) ≤ t ∧ t ≤ 1 := by
    have hp : 0 ≤ threshold l ∧ threshold l ≤ 1 := by
      by_cases hl : l < 7
      · exact ⟨(threshold_nonneg_lt hl).1, (threshold_nonneg_lt hl).2.le.trans (by norm_num)⟩
      · simp [threshold_eq_zero (by omega : 7 ≤ l)]
    constructor
    · simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hp.1
    · simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hp.2
  have hcut := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_groupResidual d l es).intervalIntegrable 0 t)
    ((continuous_groupResidual d l es).intervalIntegrable t 1)
  have hlo : (∫ x in (0:ℝ)..t, groupResidual d l es x) ≤
      ((es.map highRisk).sum:ℝ) + ((if l=0 then highRisk d else 0:ℚ):ℝ) := by
    have hI : (∫ x in (0:ℝ)..t, groupResidual d l es x) ≤
        ∫ x in (0:ℝ)..t, weightedNeighborSum l es x + ownLowEnvelope d l x := by
      apply intervalIntegral.integral_mono_on ht.1
        ((continuous_groupResidual d l es).intervalIntegrable _ _)
        (((continuous_weightedNeighborSum l es).add (continuous_ownLowEnvelope d l)).intervalIntegrable _ _)
      intro x hx
      exact groupResidual_le_low d l es ⟨hx.1,hx.2.trans ht.2⟩
    change _ ≤ ∫ x in (0:ℝ)..(threshold l:ℝ), _ at hI
    rw [intervalIntegral.integral_add
      ((continuous_weightedNeighborSum l es).intervalIntegrable _ _)
      ((continuous_ownLowEnvelope d l).intervalIntegrable _ _),
      integral_weightedNeighborSum, integral_ownLowEnvelope] at hI
    apply hI.trans
    apply add_le_add (Rat.cast_le.mpr (sum_lowRisk_le l es))
    split <;> simp [lowRisk_le_highRisk]
  have hhi : (∫ x in t..(1:ℝ), groupResidual d l es x) ≤ (highTail l:ℝ) := by
    calc
      _ ≤ ∫ x in t..(1:ℝ), (1-x)^l := by
        apply intervalIntegral.integral_mono_on ht.2
          ((continuous_groupResidual d l es).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun x : ℝ => (1-x)^l).intervalIntegrable _ _)
        intro x hx
        exact groupResidual_le_tail d l es ⟨ht.1.trans hx.1,hx.2⟩
      _ = _ := by
        rw [integral_one_sub_pow]
        simp [highTail, t, zero_pow (by omega : l+1 ≠ 0)]
  rw [groupValue_eq_residual, ← hcut]
  linarith


private theorem highRisk_le_charge (table : ℕ → ℕ → ℚ) {d : ℕ} (hd : 40 ≤ d) (e : ℕ) :
    highRisk e ≤ degreePotential table d e + highRisk d := by
  by_cases he : 40 ≤ e
  · simp [degreePotential, hd, he]
  · simp [degreePotential, hd, he, highRisk_nonneg]

private theorem highRisk_sum_le_charge (table : ℕ → ℕ → ℚ) {d : ℕ} (hd : 40 ≤ d)
    (es : List ℕ) :
    (es.map highRisk).sum ≤ (es.map (degreePotential table d)).sum + es.length * highRisk d := by
  induction es with
  | nil => simp
  | cons e es ih =>
      have he := highRisk_le_charge table hd e
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      nlinarith only [he, ih]

/-- The strict inequality for all high degrees, with no finite bound on the
degree or on the number of leaves. -/
theorem highDegree_groupValue_lt (table : ℕ → ℕ → ℚ) {d l : ℕ} {es : List ℕ}
    (hd : 40 ≤ d) (hlen : es.length = d-l) :
    groupValue d l es <
      sharp*(l+1)+((es.map (degreePotential table d)).sum:ℝ) := by
  have hm : (es.length:ℚ) ≤ d := by exact_mod_cast hlen ▸ Nat.sub_le d l
  have hδ : ((es.length:ℚ)+1)*highRisk d ≤ (2/3)^41 := by
    calc
      _ ≤ ((d:ℚ)+1)*highRisk d :=
        mul_le_mul_of_nonneg_right (add_le_add hm le_rfl) (highRisk_nonneg d)
      _ ≤ ((d:ℚ)+1)*((2/3)^(d+1)/(d+1)) :=
        mul_le_mul_of_nonneg_left (highRisk_le d) (by positivity)
      _ = (2/3)^(d+1) := mul_div_cancel₀ _ (by positivity)
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hown : (if l=0 then highRisk d else 0) ≤ highRisk d := by
    split <;> simp [highRisk_nonneg]
  have hrisk : (es.map highRisk).sum + (if l=0 then highRisk d else 0) ≤
      (es.map (degreePotential table d)).sum + (2/3)^41 := by
    nlinarith only [highRisk_sum_le_charge table hd es, hδ, hown]
  have hreal : ((es.map highRisk).sum:ℝ) + ((if l=0 then highRisk d else 0:ℚ):ℝ) ≤
      ((es.map (degreePotential table d)).sum:ℝ) + (((2/3)^41:ℚ):ℝ) := by
    exact_mod_cast hrisk
  have hc := (Rat.cast_lt (K := ℝ)).mpr (highRisk_numeric l)
  push_cast at hc
  rw [sharpRat_cast] at hc
  linarith only [groupValue_upper_split d l es, hreal, hc]


private theorem failProduct_insert (p q : List ℕ) (e : ℕ) (x : ℝ) :
    failProduct (p++e::q) x = (1-x^e)*failProduct (p++q) x := by
  simp [failProduct, mul_left_comm]

private theorem groupResidual_replace (d l : ℕ) (p q : List ℕ)
    {a b : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hab : a ≤ b)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    groupResidual d l (p++b::q) x ≤ groupResidual d l (p++a::q) x := by
  have hP := failProduct_mem_unit (p++q) hx
  by_cases hl : l = 0
  · have hQ := failProduct_mem_unit ((p++q).map (· - 1)) hx
    have hQP := failProduct_shift_le (p++q) hx
    have hxd : x^d ≤ x := by
      simpa only [pow_one] using pow_le_pow_of_le_one hx.1 hx.2 hd
    have hm : x^d*failProduct ((p++q).map (· - 1)) x ≤ x*failProduct (p++q) x :=
      mul_le_mul hxd hQP hQ.1 hx.1
    have hpow : x^(b-1) ≤ x^(a-1) :=
      pow_le_pow_of_le_one hx.1 hx.2 (by omega)
    have hdiff := mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hm)
    have hA : x^a = x*x^(a-1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    have hB : x^b = x*x^(b-1) := by rw [← pow_succ', Nat.sub_add_cancel (ha.trans hab)]
    simp only [groupResidual, ownResidual, hl, ite_true, pow_zero, one_mul, List.map_append,
      List.map_cons, failProduct_insert, hA, hB]
    simp only [List.map_append] at hdiff
    nlinarith only [hdiff]
  · have hfac : (1-x^a)*failProduct (p++q) x ≤ (1-x^b)*failProduct (p++q) x :=
      mul_le_mul_of_nonneg_right
        (sub_le_sub_left (pow_le_pow_of_le_one hx.1 hx.2 hab) 1) hP.1
    simp only [groupResidual, ownResidual, ite_eq_right hl, add_zero, failProduct_insert]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hfac 1) (pow_nonneg (sub_nonneg.mpr hx.2) _)

/-- Replacing one degree by a smaller positive degree can only increase
the group value, including the own-test term when there are no leaves. -/
theorem groupValue_replace (d l : ℕ) (p q : List ℕ)
    {a b : ℕ} (hd : 1 ≤ d) (ha : 1 ≤ a) (hab : a ≤ b) :
    groupValue d l (p++b::q) ≤ groupValue d l (p++a::q) := by
  rw [groupValue_eq_residual, groupValue_eq_residual]
  apply add_le_add_right
  exact intervalIntegral.integral_mono_on zero_le_one
    ((continuous_groupResidual d l (p++b::q)).intervalIntegrable _ _)
    ((continuous_groupResidual d l (p++a::q)).intervalIntegrable _ _)
    (fun x hx => groupResidual_replace d l p q hd ha hab hx)

private theorem groupValue_map_le (d l : ℕ) (hd : 1 ≤ d) (f : ℕ → ℕ)
    (es p : List ℕ) (hf : ∀ e ∈ es, 1 ≤ f e ∧ f e ≤ e) :
    groupValue d l (p++es) ≤ groupValue d l (p++es.map f) := by
  induction es generalizing p with
  | nil => rfl
  | cons e es ih =>
      have he := hf e (by simp)
      calc
        _ ≤ groupValue d l (p++f e::es) := groupValue_replace d l p es hd he.1 he.2
        _ ≤ _ := by
          simpa [List.append_assoc] using ih (p++[f e]) (fun k hk => hf k (by simp [hk]))

theorem groupValue_perm (d l : ℕ) {es fs : List ℕ} (hp : es.Perm fs) :
    groupValue d l es = groupValue d l fs := by
  have hP (x : ℝ) : failProduct es x = failProduct fs x :=
    (hp.map (fun e => 1-x^e)).prod_eq
  have hQ (x : ℝ) : failProduct (es.map (· - 1)) x = failProduct (fs.map (· - 1)) x :=
    ((hp.map (· - 1)).map (fun e => 1-x^e)).prod_eq
  simp only [groupValue, hP, hQ]


private theorem lowCost_sum_le (table : ℕ → ℕ → ℚ) {d : ℕ} (hd : d ≤ 8) (es : List ℕ) :
    (es.map (fun e => lowCost table d (degreeCode e))).sum ≤
      (es.map (degreePotential table d)).sum := by
  induction es with
  | nil => simp
  | cons e es ih => exact add_le_add (lowCost_le table hd) ih

/-- Sorting the encoded profile, lowering the neighbor degrees to their
envelopes, and undercharging each edge extend the finite certificate to
all actual low-degree profiles. -/
theorem lowDegree_groupValue_le (table : ℕ → ℕ → ℚ) (hcert : LowProfileCertificate table)
    {d l : ℕ} {es : List ℕ} (hd : 2 ≤ d) (hd' : d ≤ 8) (hl : l < d)
    (hlen : es.length = d-l) (he : ∀ e ∈ es, 2 ≤ e) :
    let target := sharp*(l+1)+((es.map (degreePotential table d)).sum:ℝ)
    groupValue d l es ≤ target ∧
      (groupValue d l es = target → d = 5 ∧ l = 3 ∧ es = [5,5]) := by
  let types := (es.map degreeCode).mergeSort (· ≤ ·)
  let value := exactGroupValue d l (types.map envelopeDegree)
  let budget := sharpRat*(l+1)+(types.map (lowCost table d)).sum
  let target := sharp*(l+1)+((es.map (degreePotential table d)).sum:ℝ)
  have hp : types.Perm (es.map degreeCode) := List.mergeSort_perm _ _
  have hs : types.Pairwise (· ≤ ·) := List.pairwise_mergeSort' _ _
  have ht : ∀ c ∈ types, LowCode c := by
    intro c hc
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hc)
    exact degreeCode_mem (he e hem)
  have hlen' : types.length = d-l := hp.length_eq.trans (by simpa using hlen)
  have hbound : value ≤ budget ∧ (value = budget → d = 5 ∧ l = 3 ∧ types = [5,5]) :=
    hcert d l types hd hd' hl hlen' hs ht
  have hv : groupValue d l es ≤ (value:ℝ) := by
    dsimp only [value]
    rw [exactGroupValue_eq, groupValue_perm d l (hp.map envelopeDegree), List.map_map]
    simpa using groupValue_map_le d l (by omega) (envelopeDegree ∘ degreeCode) es []
      (fun e hem => ⟨envelopeDegree_pos (he e hem), envelopeDegree_le⟩)
  have hcost : (types.map (lowCost table d)).sum ≤ (es.map (degreePotential table d)).sum := by
    rw [(hp.map (lowCost table d)).sum_eq, List.map_map]
    exact lowCost_sum_le table hd' es
  have hb : (budget:ℝ) ≤ target := by
    dsimp only [budget, target]
    push_cast
    rw [sharpRat_cast]
    exact add_le_add le_rfl (by simpa only [Rat.cast_list_sum] using
      (Rat.cast_le (K := ℝ)).mpr hcost)
  have hvb : (value:ℝ) ≤ (budget:ℝ) := Rat.cast_le.mpr hbound.1
  change groupValue d l es ≤ target ∧ _
  refine ⟨hv.trans (hvb.trans hb), ?_⟩
  intro heq
  have hEqR : (value:ℝ) = (budget:ℝ) := le_antisymm hvb (hb.trans (heq.symm.le.trans hv))
  have hEq : value = budget := by exact_mod_cast hEqR
  obtain ⟨hD,hL,hT⟩ := hbound.2 hEq
  refine ⟨hD,hL,?_⟩
  change es = List.replicate 2 5
  apply List.eq_replicate_iff.mpr
  refine ⟨by omega, ?_⟩
  intro e hem
  have hm : degreeCode e ∈ types := hp.mem_iff.mpr (List.mem_map_of_mem hem)
  rw [hT] at hm
  have hcode : degreeCode e = 5 := by simpa using hm
  unfold degreeCode at hcode
  split_ifs at hcode <;> omega

#print axioms exactPolyIntegral_eq
#print axioms highRisk_le
#print axioms highRisk_numeric
#print axioms highDegree_groupValue_lt
#print axioms lowDegree_groupValue_le

end KiwiLean.AuditC3
