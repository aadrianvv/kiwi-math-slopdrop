module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds for symmetric positive partial fractions in the Cayley variable. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Finset

/-- Positive poles and the weights of the paired partial fractions. -/
structure PairedResidues (m : ℝ) where
  poles : Finset ℝ
  q : ℝ → ℝ
  d : ℝ → ℝ
  qZero : ℝ
  hasZero : Bool
  pole_pos : ∀ p ∈ poles, 0 < p
  pole_lt_one : ∀ p ∈ poles, p < 1
  q_nonneg : ∀ p ∈ poles, 0 ≤ q p
  d_nonneg : ∀ p ∈ poles, 0 ≤ d p
  qZero_nonneg : 0 ≤ qZero
  qZero_of_no_zero : hasZero = false → qZero = 0
  q_mass : qZero + 2*(∑ p ∈ poles, q p) = 1/m
  d_mass : (∑ p ∈ poles, d p) = 1/(m*(m-1))
  pole_count : 2*(poles.card : ℝ)+(if hasZero then 1 else 0)=m-1

namespace PairedResidues

noncomputable def pairRecip (r p : ℝ) : ℝ := (r-p)⁻¹ + (r+p)⁻¹

noncomputable def pairSquares (r p : ℝ) : ℝ := ((r-p)⁻¹)^2 + ((r+p)⁻¹)^2

variable {m : ℝ} (A : PairedResidues m)

noncomputable def sumSquares (r : ℝ) : ℝ :=
  (if A.hasZero then (r⁻¹)^2 else 0) + ∑ p ∈ A.poles, pairSquares r p

noncomputable def ratioQ (r : ℝ) : ℝ :=
  A.qZero/r + ∑ p ∈ A.poles, A.q p * pairRecip r p

noncomputable def ratioR (r : ℝ) : ℝ :=
  ∑ p ∈ A.poles, A.d p / (r^2-p^2)

private theorem squareDifference_factor (r p : ℝ) : r^2-p^2 = (r-p)*(r+p) := by ring

private theorem pairRecip_eq {r p : ℝ} (hne : r ≠ p) (hadd : 0 < r+p) :
    pairRecip r p = 2*r/(r^2-p^2) := by
  rw [pairRecip, squareDifference_factor]
  field_simp [sub_ne_zero.mpr hne, hadd.ne']
  ring

private theorem pairSquares_eq {r p : ℝ} (hne : r ≠ p) (hadd : 0 < r+p) :
    pairSquares r p = 2*(r^2+p^2)/(r^2-p^2)^2 := by
  rw [pairSquares, squareDifference_factor]
  field_simp [sub_ne_zero.mpr hne, hadd.ne']
  ring

private theorem pairSquares_ge_two {r p : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hp : 0 < p) (hp1 : p ≤ 1) (hne : r ≠ p) : 2 ≤ pairSquares r p := by
  have ha : 0 < r+p := by linarith
  have hD : r^2-p^2 ≠ 0 := by
    rw [squareDifference_factor]
    exact mul_ne_zero (sub_ne_zero.mpr hne) ha.ne'
  have h2r : r^2 ≤ 1 := by simpa using (sq_le_sq₀ hr (by norm_num : (0:ℝ) ≤ 1)).mpr hr1
  have h2p : p^2 ≤ 1 := by simpa using (sq_le_sq₀ hp.le (by norm_num : (0:ℝ) ≤ 1)).mpr hp1
  have h4r : r^2*r^2 ≤ r^2 := by simpa using mul_le_mul_of_nonneg_left h2r (sq_nonneg r)
  have h4p : p^2*p^2 ≤ p^2 := by simpa using mul_le_mul_of_nonneg_left h2p (sq_nonneg p)
  have hc : 0 ≤ r^2*p^2 := mul_nonneg (sq_nonneg r) (sq_nonneg p)
  rw [pairSquares_eq hne ha]
  apply (le_div_iff₀ (sq_pos_of_ne_zero hD)).mpr
  nlinarith only [h4r,h4p,hc]

private theorem centerSquares_ge {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hzero : A.hasZero = true → r ≠ 0) :
    (if A.hasZero then 1 else 0 : ℝ) ≤ (if A.hasZero then (r⁻¹)^2 else 0) := by
  cases h : A.hasZero
  · simp
  · simp only [ite_true, inv_pow]
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm (hzero h))
    have hInv := (inv_le_inv₀ (by norm_num : (0:ℝ) < 1) hrpos).mpr hr1
    have hSq := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) (inv_nonneg.mpr hr)).mpr
      (by simpa using hInv)
    simpa [inv_pow] using hSq

/-- Each pair contributes at least two to the reciprocal-square sum. -/
theorem sumSquares_lower {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hne : ∀ p ∈ A.poles, r ≠ p) (hzero : A.hasZero = true → r ≠ 0) :
    m-1 ≤ A.sumSquares r := by
  have hpair := sum_le_sum (s := A.poles)
    (fun p hp => pairSquares_ge_two hr hr1 (A.pole_pos p hp) (A.pole_lt_one p hp).le (hne p hp))
  have hcenter := A.centerSquares_ge hr hr1 hzero
  rw [sum_const,nsmul_eq_mul,mul_comm] at hpair
  rw [← A.pole_count, sumSquares]
  linarith only [hpair, hcenter]

private theorem pairSquares_nonneg (r p : ℝ) : 0 ≤ pairSquares r p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem pairSquares_le_sumSquares (r : ℝ) {p : ℝ} (hp : p ∈ A.poles) :
    pairSquares r p ≤ A.sumSquares r := by
  have h := single_le_sum (s := A.poles) (f := pairSquares r)
    (fun p _ => pairSquares_nonneg r p) hp
  unfold sumSquares
  have hc : 0 ≤ (if A.hasZero then (r⁻¹)^2 else 0) := by positivity
  linarith only [h,hc]

private theorem weightedQ_bound {r B : ℝ} (hm : 0 < m) (hB : 2 ≤ B)
    (hpair : ∀ p ∈ A.poles, r * pairRecip r p ≤ B) :
    5*m*r*A.ratioQ r ≤ (5/2)*B := by
  have hcenter : r * (A.qZero/r) ≤ A.qZero := by
    by_cases h : r = 0
    · simpa [h] using A.qZero_nonneg
    · rw [mul_comm r, div_mul_cancel₀ _ h]
  have hcenter' : A.qZero ≤ (A.qZero/2)*B := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ B/2 by linarith) A.qZero_nonneg
    linarith only [h]
  have hsum : (∑ p ∈ A.poles, A.q p*(r*pairRecip r p)) ≤
      (∑ p ∈ A.poles, A.q p)*B := by
    rw [sum_mul]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hpair p hp) (A.q_nonneg p hp)
  have hlin : r*A.ratioQ r = r*(A.qZero/r) + ∑ p ∈ A.poles, A.q p*(r*pairRecip r p) := by
    rw [ratioQ, mul_add, mul_sum]
    congr 1
    apply sum_congr rfl
    intro p _
    ring
  have hmass : m*(A.qZero+2*(∑ p ∈ A.poles, A.q p)) = 1 := by
    rw [A.q_mass, mul_one_div_cancel hm.ne']
  have hfactor : 5*m*(A.qZero/2+(∑ p ∈ A.poles, A.q p)) = (5/2 : ℝ) := by
    linarith only [hmass]
  calc
    5*m*r*A.ratioQ r = 5*m*(r*A.ratioQ r) := by ring
    _ ≤ 5*m*((A.qZero/2)*B + (∑ p ∈ A.poles, A.q p)*B) := by
      rw [hlin]
      exact mul_le_mul_of_nonneg_left (add_le_add (hcenter.trans hcenter') hsum)
        (by positivity)
    _ = (5*m*(A.qZero/2+(∑ p ∈ A.poles, A.q p)))*B := by ring
    _ = (5/2)*B := by rw [hfactor]

/-- The inner-region bound for the degree-one-lower numerator. -/
theorem inner_ratioQ {r : ℝ} (hm : 128 ≤ m) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hr2 : r^2 ≤ 1/2) (hne : ∀ p ∈ A.poles, r ≠ p)
    (hzero : A.hasZero = true → r ≠ 0) :
    5*m*r*A.ratioQ r ≤ (5/2)*Real.sqrt (A.sumSquares r) := by
  have hS := A.sumSquares_lower hr hr1 hne hzero
  have hSpos : 0 ≤ A.sumSquares r := by linarith only [hS, hm]
  have hsqrt := Real.sqrt_nonneg (A.sumSquares r)
  have hsq := Real.sq_sqrt hSpos
  apply A.weightedQ_bound (by linarith only [hm])
  · apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) hsqrt).mp
    rw [hsq]
    linarith only [hS, hm]
  intro p hp
  have hpair : (pairRecip r p)^2 ≤ 2*pairSquares r p := by
    unfold pairRecip pairSquares
    nlinarith only [sq_nonneg ((r-p)⁻¹ - (r+p)⁻¹)]
  have hbound : (r*pairRecip r p)^2 ≤ A.sumSquares r := calc
    _ = r^2*(pairRecip r p)^2 := by ring
    _ ≤ (1/2)*(pairRecip r p)^2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
    _ ≤ pairSquares r p := by linarith only [hpair]
    _ ≤ _ := A.pairSquares_le_sumSquares r hp
  by_cases h : 0 ≤ r*pairRecip r p
  · apply (sq_le_sq₀ h hsqrt).mp
    simpa only [hsq] using hbound
  · exact (le_of_lt (lt_of_not_ge h)).trans hsqrt

private theorem abs_inv_diff_bound (r p : ℝ) :
    |(r^2-p^2)⁻¹| ≤ pairSquares r p/2 := by
  rw [squareDifference_factor, show (((r-p)*(r+p))⁻¹ : ℝ) =
    (r-p)⁻¹*(r+p)⁻¹ by
      simp only [← one_div, div_mul_div_comm, one_mul], abs_mul, pairSquares]
  have h := sq_nonneg (|(r-p)⁻¹| - |(r+p)⁻¹|)
  nlinarith only [h, sq_abs ((r-p)⁻¹), sq_abs ((r+p)⁻¹)]

/-- The inner-region bound for the degree-two-lower numerator. -/
theorem inner_ratioR {r : ℝ} (hm : 1 < m) :
    |A.ratioR r| ≤ A.sumSquares r/(2*m*(m-1)) := by
  have hbound : ∀ p ∈ A.poles,
      |A.d p/(r^2-p^2)| ≤ A.d p*(A.sumSquares r/2) := by
    intro p hp
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (A.d_nonneg p hp)]
    exact mul_le_mul_of_nonneg_left
      ((abs_inv_diff_bound r p).trans (div_le_div_of_nonneg_right
        (A.pairSquares_le_sumSquares r hp) (by norm_num))) (A.d_nonneg p hp)
  calc
    |A.ratioR r| ≤ ∑ p ∈ A.poles, |A.d p/(r^2-p^2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ A.poles, A.d p*(A.sumSquares r/2) := sum_le_sum hbound
    _ = A.sumSquares r/(2*m*(m-1)) := by
      rw [← sum_mul, A.d_mass]
      have hm₀ : m ≠ 0 := by linarith
      have hm₁ : m-1 ≠ 0 := by linarith
      field_simp [hm₀, hm₁]

private theorem inv_diff_nonpos {r p : ℝ} (hr : 0 ≤ r) (hrp : r ≤ p) :
    (r^2-p^2)⁻¹ ≤ 0 := by
  have hp : 0 ≤ p := hr.trans hrp
  exact inv_nonpos.mpr (sub_nonpos.mpr ((sq_le_sq₀ hr hp).mpr hrp))

private theorem pairRecip_nonpos {r p : ℝ} (hr : 0 ≤ r) (hp : 0 < p)
    (hrp : r ≤ p) (hne : r ≠ p) : pairRecip r p ≤ 0 := by
  rw [pairRecip_eq hne (by linarith : 0 < r+p), div_eq_mul_inv]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (inv_diff_nonpos hr hrp)

/-- If there are no positive poles below the evaluation point, both ratio estimates
    use the nonpositive contributions from the pairs. -/
theorem outer_ratios_empty {r : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (hne : ∀ p ∈ A.poles, r ≠ p) (hbelow : ∀ p ∈ A.poles, r ≤ p) :
    5*m*r*A.ratioQ r ≤ 5 ∧ A.ratioR r ≤ 0 := by
  constructor
  · have h := A.weightedQ_bound hm (B := 2) le_rfl (r := r)
      (fun p hp => (mul_nonpos_of_nonneg_of_nonpos hr
        (pairRecip_nonpos hr (A.pole_pos p hp) (hbelow p hp) (hne p hp))).trans (by norm_num))
    norm_num at h
    exact h
  · apply sum_nonpos
    intro p hp
    rw [div_eq_mul_inv]
    exact mul_nonpos_of_nonneg_of_nonpos (A.d_nonneg p hp) (inv_diff_nonpos hr (hbelow p hp))

private theorem sumSquares_with_pole {r p : ℝ} (hp : p ∈ A.poles) (hr : 0 ≤ r)
    (hr1 : r ≤ 1) (hne : ∀ p ∈ A.poles, r ≠ p) (hzero : A.hasZero = true → r ≠ 0) :
    1/(r-p)^2 + m - 3 ≤ A.sumSquares r := by
  classical
  have hothers := sum_le_sum (s := A.poles.erase p) (fun q hq =>
    pairSquares_ge_two hr hr1
      (A.pole_pos q (mem_of_mem_erase hq)) (A.pole_lt_one q (mem_of_mem_erase hq)).le
      (hne q (mem_of_mem_erase hq)))
  rw [sum_const, nsmul_eq_mul] at hothers
  have hsingle : 1/(r-p)^2 ≤ pairSquares r p := by
    rw [one_div, ← inv_pow, pairSquares]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hsum := sum_erase_add (s := A.poles) (pairSquares r) hp
  have hcard : ((A.poles.erase p).card : ℝ)+1 = (A.poles.card : ℝ) := by
    exact_mod_cast card_erase_add_one hp
  have hc := A.centerSquares_ge hr hr1 hzero
  have hcount := A.pole_count
  unfold sumSquares
  linarith only [hothers, hsingle, hsum, hcard, hc, hcount]

private theorem pairRecip_outer {r p δ : ℝ} (hr : 0 < r) (hp : 0 < p) (hne : r ≠ p)
    (hδ : 0 < δ) (hmin : p < r → δ ≤ r-p) :
    pairRecip r p ≤ δ⁻¹+r⁻¹ := by
  by_cases h : p < r
  · unfold pairRecip
    exact add_le_add ((inv_le_inv₀ (sub_pos.mpr h) hδ).mpr (hmin h))
      ((inv_le_inv₀ (by linarith : 0 < r+p) hr).mpr (by linarith))
  · exact (pairRecip_nonpos hr.le hp (le_of_not_gt h) hne).trans (by positivity)

/-- Choose the nearest positive pole below the evaluation point and bound both
    weighted ratios in terms of its distance. -/
theorem outer_ratios_nonempty {r c : ℝ} (hm : 1 < m) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hne : ∀ p ∈ A.poles, r ≠ p) (hzero : A.hasZero = true → r ≠ 0)
    (hbelow : ∃ p ∈ A.poles, p < r) (hc : 0 ≤ c) (hc' : c ≤ 2*m^2*r^2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
      1/δ^2+m-3 ≤ A.sumSquares r ∧
      5*m*r*A.ratioQ r ≤ (5/2)*(r/δ+1) ∧
      c*A.ratioR r ≤ m/(m-1)*(r/δ+1) := by
  classical
  have hnonempty : (A.poles.filter (· < r)).Nonempty := by
    obtain ⟨p, hp, hpr⟩ := hbelow
    exact ⟨p, mem_filter.mpr ⟨hp, hpr⟩⟩
  obtain ⟨p, hp', hmin⟩ := exists_min_image (A.poles.filter (· < r)) (fun p => r-p) hnonempty
  obtain ⟨hp, hpr⟩ := mem_filter.mp hp'
  let δ := r-p
  have hδ : 0 < δ := sub_pos.mpr hpr
  have hδr : δ ≤ r := sub_le_self _ (A.pole_pos p hp).le
  have hrpos : 0 < r := hδ.trans_le hδr
  have hB : 2 ≤ r/δ+1 := by
    have := (le_div_iff₀ hδ).mpr (by simpa using hδr : 1*δ ≤ r)
    linarith only [this]
  have hterm : ∀ q ∈ A.poles, pairRecip r q ≤ δ⁻¹+r⁻¹ :=
    fun q hq => pairRecip_outer hrpos (A.pole_pos q hq) (hne q hq) hδ
      (fun hqr => hmin q (mem_filter.mpr ⟨hq,hqr⟩))
  have hscaled : r*(δ⁻¹+r⁻¹) = r/δ+1 := by
    rw [mul_add, ← div_eq_mul_inv, mul_inv_cancel₀ hrpos.ne']
  have hqbound := A.weightedQ_bound (by linarith only [hm]) hB
    (fun q hq => (mul_le_mul_of_nonneg_left (hterm q hq) hr).trans_eq hscaled)
  refine ⟨δ, hδ, hδr, A.sumSquares_with_pole hp hr hr1 hne hzero, hqbound, ?_⟩
  have hpartial : ∀ q ∈ A.poles,
      (r^2-q^2)⁻¹ ≤ (δ⁻¹+r⁻¹)/(2*r) := by
    intro q hq
    apply (le_div_iff₀ (by positivity : 0 < 2*r)).mpr
    rw [mul_comm, ← div_eq_mul_inv, ← pairRecip_eq (hne q hq)
      (by linarith only [hrpos, A.pole_pos q hq] : 0 < r+q)]
    exact hterm q hq
  let cap := (δ⁻¹+r⁻¹)/(2*r)
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hR := calc
    A.ratioR r = ∑ q ∈ A.poles, A.d q * (r^2-q^2)⁻¹ := by
      simp only [ratioR, div_eq_mul_inv]
    _ ≤ ∑ q ∈ A.poles, A.d q * cap :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hpartial q hq) (A.d_nonneg q hq)
    _ = (1/(m*(m-1)))*cap := by rw [← sum_mul, A.d_mass]
  have hm₀ : 0 < m := by linarith only [hm]
  have hm₁ : 0 < m-1 := sub_pos.mpr hm
  calc
    c*A.ratioR r ≤ c*((1/(m*(m-1)))*cap) := mul_le_mul_of_nonneg_left hR hc
    _ ≤ (2*m^2*r^2)*((1/(m*(m-1)))*cap) :=
      mul_le_mul_of_nonneg_right hc' (mul_nonneg (by positivity) hcap)
    _ = m/(m-1)*(r/δ+1) := by
      rw [← hscaled]
      dsimp [cap]
      field_simp [hm₀.ne', hm₁.ne', hrpos.ne', hδ.ne']

end PairedResidues

end KiwiLean.Wave56_7

#print axioms KiwiLean.Wave56_7.PairedResidues.sumSquares_lower
#print axioms KiwiLean.Wave56_7.PairedResidues.inner_ratioQ
#print axioms KiwiLean.Wave56_7.PairedResidues.inner_ratioR
#print axioms KiwiLean.Wave56_7.PairedResidues.outer_ratios_empty
#print axioms KiwiLean.Wave56_7.PairedResidues.outer_ratios_nonempty
