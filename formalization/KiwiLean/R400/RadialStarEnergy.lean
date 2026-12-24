import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# A strict Dirichlet trial-energy bound for the R400 trace-14 star

Each gap of angular width w is tested independently in log-polar coordinates.
A parabolic angular bump vanishing on both radial sides is multiplied by a
piecewise linear radial bump supported on [-w/2,w/2]. This file proves the
actual partial derivatives and cell energy, then aggregates over finitely many
gaps. It supplies neither condenser-modulus equivalence nor the holomorphic
trace bound.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped Interval

namespace KiwiLean.R400.RadialStarEnergy

noncomputable section

/-- Angular test profile, vanishing at the two radial edges. -/
def h (w t : ℝ) : ℝ := t * (w - t) / w
def hPrime (w t : ℝ) : ℝ := (w - 2 * t) / w

/-- The half-tent, used with σ = -1 on the left and σ = 1 on the right. -/
def ramp (w σ x : ℝ) : ℝ := 1 - σ * 2 * x / w

def weight (L : ℝ) : ℝ := 15 / (22 * L)

/-- One polynomial branch of the actual trial potential. a = 0,1 on the
negative and positive half-cells, respectively. -/
def cell (L w a σ x t : ℝ) : ℝ :=
  a * x / L + weight L * ramp w σ x * h w t

def axial (L w a σ t : ℝ) : ℝ :=
  a / L - weight L * (σ * 2 / w) * h w t

def transverse (L w σ x t : ℝ) : ℝ :=
  weight L * ramp w σ x * hPrime w t

def hEnergy (L w a σ x t : ℝ) : ℝ :=
  axial L w a σ t ^ 2 + transverse L w σ x t ^ 2

theorem cell_hasDerivAt_x (L w a σ x t : ℝ) :
    HasDerivAt (fun y => cell L w a σ y t) (axial L w a σ t) x := by
  have first := (((hasDerivAt_id x).const_mul a).div_const L)
  have rr := (hasDerivAt_const x (1 : ℝ)).sub
    (((hasDerivAt_id x).const_mul (σ * 2)).div_const w)
  have k := first.add ((rr.const_mul (weight L)).mul_const (h w t))
  refine k.congr_deriv ?_
  dsimp [axial]
  ring

theorem cell_hasDerivAt_t (L w a σ x t : ℝ) :
    HasDerivAt (cell L w a σ x) (transverse L w σ x t) t := by
  have hh := ((hasDerivAt_id t).mul ((hasDerivAt_const t w).sub (hasDerivAt_id t))).div_const w
  have k := (hasDerivAt_const t (a*x/L)).add (hh.const_mul (weight L * ramp w σ x))
  refine k.congr_deriv ?_
  dsimp [transverse, hPrime]
  ring

private theorem integral_affine_sq (A B l r : ℝ) :
    (∫ x in l..r, (A + B*x)^2) =
      A^2 * (r-l) + A*B * (r^2-l^2) + (B^2/3)*(r^3-l^3) := by
  let P : ℝ → ℝ := fun x => A^2*x + A*B*x^2 + B^2/3*x^3
  have hd (x : ℝ) : HasDerivAt P ((A+B*x)^2) x := by
    have k := (((hasDerivAt_id x).const_mul (A^2)).add
      (((hasDerivAt_id x).pow 2).const_mul (A*B))).add
      (((hasDerivAt_id x).pow 3).const_mul (B^2/3))
    refine k.congr_deriv ?_
    norm_num
    ring
  have ci : Continuous (fun x : ℝ => (A+B*x)^2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (ci.intervalIntegrable l r)]
  dsimp [P]
  ring

private theorem rampSq_left {w : ℝ} (hw : w ≠ 0) :
    (∫ x in -(w/2)..0, ramp w (-1) x ^ 2) = w/6 := by
  have e (x : ℝ) : ramp w (-1) x = 1 + (2/w)*x := by unfold ramp; ring
  simp_rw [e, integral_affine_sq]
  field_simp [hw]
  ring

private theorem rampSq_right {w : ℝ} (hw : w ≠ 0) :
    (∫ x in 0..w/2, ramp w 1 x ^ 2) = w/6 := by
  have e (x : ℝ) : ramp w 1 x = 1 + (-2/w)*x := by unfold ramp; ring
  simp_rw [e, integral_affine_sq]
  field_simp [hw]
  ring

private theorem integrate_cell_x (L w a σ t l r : ℝ) :
    (∫ x in l..r, hEnergy L w a σ x t) =
      axial L w a σ t ^ 2 * (r-l) +
        (weight L * hPrime w t)^2 * ∫ x in l..r, ramp w σ x ^ 2 := by
  have e (x : ℝ) :
      hEnergy L w a σ x t =
        axial L w a σ t ^ 2 + (weight L * hPrime w t)^2 * ramp w σ x ^ 2 := by
    unfold hEnergy transverse
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (by exact (by unfold ramp; fun_prop : Continuous (fun x : ℝ =>
      (weight L * hPrime w t)^2 * ramp w σ x ^ 2)).intervalIntegrable l r)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp [smul_eq_mul, mul_comm]

/-- Exact sum of the two half-cell integrals and the outer radial-only interval.
The latter contributes (L - w/2)/L² per unit angular width. -/
def localEnergy (L w : ℝ) : ℝ :=
  ∫ t in 0..w, (∫ x in -(w/2)..0, hEnergy L w 0 (-1) x t) +
    (∫ x in 0..w/2, hEnergy L w 1 1 x t) + (L - w/2)/L^2

private theorem integrate_h (w : ℝ) (hw : w ≠ 0) :
    (∫ t in 0..w, h w t) = w^2/6 := by
  let P : ℝ → ℝ := fun t => t^2/2 - t^3/(3*w)
  have hd (t : ℝ) : HasDerivAt P (h w t) t := by
    have k := (((hasDerivAt_id t).pow 2).div_const 2).sub
      (((hasDerivAt_id t).pow 3).div_const (3*w))
    refine k.congr_deriv ?_
    norm_num [h]
    field_simp [hw]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (by unfold h; fun_prop : Continuous (h w)).intervalIntegrable 0 w)]
  dsimp [P]
  field_simp [hw]
  ring

private theorem integrate_hSq (w : ℝ) (hw : w ≠ 0) :
    (∫ t in 0..w, h w t ^ 2) = w^3/30 := by
  let P : ℝ → ℝ := fun t => t^3/3 - t^4/(2*w) + t^5/(5*w^2)
  have hd (t : ℝ) : HasDerivAt P (h w t ^ 2) t := by
    have k := ((((hasDerivAt_id t).pow 3).div_const 3).sub
      (((hasDerivAt_id t).pow 4).div_const (2*w))).add
      (((hasDerivAt_id t).pow 5).div_const (5*w^2))
    refine k.congr_deriv ?_
    norm_num [h]
    field_simp [hw]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (by exact (by unfold h; fun_prop : Continuous (fun t => h w t ^ 2)).intervalIntegrable 0 w)]
  dsimp [P]
  field_simp [hw]
  ring

private theorem integrate_hPrimeSq (w : ℝ) (hw : w ≠ 0) :
    (∫ t in 0..w, hPrime w t ^ 2) = w/3 := by
  have e (t : ℝ) : hPrime w t = 1 + (-2/w)*t := by unfold hPrime; field_simp; ring
  simp_rw [e, integral_affine_sq]
  field_simp [hw]
  ring

/-- The exact energy of the deformation in a single angular gap.
Relative to the undeformed radial trial, the saving is (5/44) w²/L². -/
theorem localEnergy_eq (L w : ℝ) (hL : 0 < L) (hw : 0 < w) :
    localEnergy L w = w/L - (5/44) * w^2 / L^2 := by
  have e (t : ℝ) :
      (∫ x in -(w/2)..0, hEnergy L w 0 (-1) x t) +
        (∫ x in 0..w/2, hEnergy L w 1 1 x t) + (L-w/2)/L^2 =
        1/L + (-2*weight L/L) * h w t +
          (4 * weight L^2 / w) * h w t^2 +
          (w/3 * weight L^2) * hPrime w t^2 := by
    rw [integrate_cell_x, integrate_cell_x, rampSq_left hw.ne', rampSq_right hw.ne']
    unfold axial
    field_simp [hL.ne', hw.ne']
    ring
  have cont_h : Continuous (h w) := by unfold h; fun_prop
  have cont_hd : Continuous (hPrime w) := by unfold hPrime; fun_prop
  unfold localEnergy
  simp_rw [e]
  have ca : Continuous (fun t => (-2*weight L/L) * h w t) := by fun_prop
  have cb : Continuous (fun t => (4*weight L^2/w) * h w t^2) := by fun_prop
  have cc : Continuous (fun t => (w/3*weight L^2) * hPrime w t^2) := by fun_prop
  have c0 : Continuous (fun _ : ℝ => 1 / L) := continuous_const
  have split3 := intervalIntegral.integral_add (μ := volume)
    (((c0.add ca).add cb).intervalIntegrable 0 w) (cc.intervalIntegrable 0 w)
  have split2 := intervalIntegral.integral_add (μ := volume)
    ((c0.add ca).intervalIntegrable 0 w) (cb.intervalIntegrable 0 w)
  have split1 := intervalIntegral.integral_add (μ := volume)
    (c0.intervalIntegrable 0 w) (ca.intervalIntegrable 0 w)
  simp only [Pi.add_apply] at split3 split2 split1
  rw [split3, split2, split1, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integrate_h w hw.ne', integrate_hSq w hw.ne', integrate_hPrimeSq w hw.ne']
  simp only [smul_eq_mul, sub_zero]
  unfold weight
  field_simp [hL.ne', hw.ne']
  ring

/-- Arbitrary gap widths, not just equal rays. Only their total angle and a
bound on the number of gaps are used. -/
theorem total_energy_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ) {L : ℝ}
    (hL : 0 < L) (positive : ∀ i ∈ s, 0 < w i)
    (ang : ∑ i ∈ s, w i = 2 * Real.pi) (count : s.card ≤ 7) :
    (∑ i ∈ s, localEnergy L (w i)) ≤
      2 * Real.pi / L - (5/44 : ℝ) * (2*Real.pi)^2 / (7*L^2) := by
  have ssum : 0 ≤ ∑ i ∈ s, w i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (w i))
  have nle : (s.card : ℝ) ≤ 7 := by exact_mod_cast count
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := w)
  rw [ang] at cs
  have lower : (2*Real.pi)^2 / 7 ≤ ∑ i ∈ s, w i ^ 2 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 7)).mpr
      (cs.trans ((mul_le_mul_of_nonneg_right nle ssum).trans_eq (mul_comm _ _)))
  have id : (∑ i ∈ s, localEnergy L (w i)) =
      2*Real.pi/L - (5/44/L^2 : ℝ) * ∑ i ∈ s, w i^2 := by
    calc
      _ = ∑ i ∈ s, (w i/L - (5/44/L^2 : ℝ) * w i^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [localEnergy_eq L (w i) hL (positive i hi)]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, ang]
  rw [id]
  have bound := mul_le_mul_of_nonneg_left lower (by positivity : (0 : ℝ) ≤ 5/44/L^2)
  have identity : (5/44 / L^2 : ℝ) * ((2*Real.pi)^2 / 7) =
      (5/44 : ℝ) * (2*Real.pi)^2/(7*L^2) := by ring
  rw [identity] at bound
  exact sub_le_sub_left bound _

end

end KiwiLean.R400.RadialStarEnergy
