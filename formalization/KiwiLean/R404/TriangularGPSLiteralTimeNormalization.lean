import KiwiLean.R404.TriangularMultipointLimitInputs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! R404 PROOF §2: the literal GPS clock for parameters approaching
the critical parameter from either side. The sharp critical four-arm
normalizer is an explicit hypothesis, and no scaling-limit theorem
is used in this arithmetic normalization. -/

noncomputable section

open Set Filter Function
open scoped Topology

namespace KiwiLean.R404.Triangular

def gpsParameterSign (x : ℝ) : ℝ :=
  if x < 0 then -1 else if x = 0 then 0 else 1

theorem gpsParameterSign_mul_abs (x : ℝ) : gpsParameterSign x * |x| = x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [gpsParameterSign,ite_eq_left h,abs_of_neg h,neg_one_mul,neg_neg]
  · subst x
    simp [gpsParameterSign]
  · rw [gpsParameterSign,ite_eq_right h.not_gt,ite_eq_right h.ne',abs_of_pos h,one_mul]

def gpsLogQuot (x : ℝ) : ℝ :=
  if x = 0 then 1 else -Real.log (1-x) / x

theorem continuousAt_gpsLogQuot_zero : ContinuousAt gpsLogQuot 0 := by
  let f (x : ℝ) := -Real.log (1-x)
  have hD₁ : HasDerivAt (fun x : ℝ => 1-x) (-1) 0 := by
    exact (hasDerivAt_id (0 : ℝ)).const_sub 1
  have hD : HasDerivAt f 1 0 := by
    have H := (Real.hasDerivAt_log (x := 1-0) (by norm_num)).comp (0 : ℝ) hD₁
    have H' : HasDerivAt (fun x : ℝ => -Real.log (1-x)) (-((1-0)⁻¹ * (-1))) 0 := H.neg
    simpa only [f,sub_zero,inv_one,one_mul,neg_neg] using H'
  rw [continuousAt_iff_punctured_nhds]
  have h0 : gpsLogQuot 0 = 1 := by simp [gpsLogQuot]
  rw [h0]
  refine (hasDerivAt_iff_tendsto_slope.1 hD).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ∉ ({0} : Set ℝ))
  have hx' : x ≠ 0 := hx
  rw [slope_def_field,gpsLogQuot,ite_eq_right hx']
  simp [f]

theorem gpsLogQuot_mul (x : ℝ) : x * gpsLogQuot x = -Real.log (1-x) := by
  by_cases hx : x = 0
  · subst x
    simp [gpsLogQuot]
  · rw [gpsLogQuot,ite_eq_right hx,mul_comm,div_mul_cancel₀ _ hx]

def gpsFourArmClock (fourArm : ℝ → ℝ) (R : ℝ) : ℝ :=
  R^(-(2 : ℝ))/fourArm R

def gpsLiteralTime (fourArm ell : ℝ → ℝ) (R : ℝ) : ℝ :=
  -gpsParameterSign (ell R)*Real.log (1-2*|ell R| *R^(-(3/4 : ℝ)))/gpsFourArmClock fourArm R

theorem gpsLiteralTime_factor {fourArm ell : ℝ → ℝ} {R : ℝ} (hR : 0 < R) :
    gpsLiteralTime fourArm ell R =
      2*ell R * gpsLogQuot (2*|ell R| *R^(-(3/4 : ℝ))) * (fourArm R*R^(5/4 : ℝ)) := by
  let x := ell R
  let h := R^(-(3/4 : ℝ))
  let t := 2*|x| *h
  have H : -gpsParameterSign x * Real.log (1-t) = 2*x*h*gpsLogQuot t := by
    calc
      _ = gpsParameterSign x * (t*gpsLogQuot t) := by rw [gpsLogQuot_mul]; ring
      _ = 2*(gpsParameterSign x * |x|)*h*gpsLogQuot t := by dsimp [t]; ring
      _ = _ := by rw [gpsParameterSign_mul_abs]
  have hRatio : R^(-(3/4 : ℝ))/R^(-(2 : ℝ)) = R^(5/4 : ℝ) := by
    rw [← Real.rpow_sub hR]
    congr 1
    norm_num
  change -gpsParameterSign x * Real.log (1-t)/(R^(-(2 : ℝ))/fourArm R) = _
  rw [H,div_div_eq_mul_div,← hRatio]
  dsimp only [h,x,t]
  ring

theorem tendsto_gpsLiteralTime {fourArm ell : ℝ → ℝ} {c ell₀ : ℝ}
    (hFour : Tendsto (fun R : ℝ => fourArm R*R^(5/4 : ℝ)) atTop (𝓝 c))
    (hell : Tendsto ell atTop (𝓝 ell₀)) :
    Tendsto (gpsLiteralTime fourArm ell) atTop (𝓝 (2*c*ell₀)) := by
  have hMesh : Tendsto (fun R : ℝ => R^(-(3/4 : ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hSmall : Tendsto (fun R : ℝ => 2*|ell R| *R^(-(3/4 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hell.abs.const_mul 2).mul hMesh
  have hQuot : Tendsto (fun R => gpsLogQuot (2*|ell R| *R^(-(3/4 : ℝ)))) atTop (𝓝 1) := by
    have H := continuousAt_gpsLogQuot_zero.tendsto.comp hSmall
    rw [show gpsLogQuot 0 = 1 by simp [gpsLogQuot]] at H
    exact H
  have H := ((hell.const_mul 2).mul hQuot).mul hFour
  have Hc : 2*ell₀*1*c = 2*c*ell₀ := by ring
  rw [Hc] at H
  exact H.congr' ((eventually_gt_atTop (0 : ℝ)).mono (fun R hR => (gpsLiteralTime_factor hR).symm))

theorem NearCriticalMultipointPath.tendsto_gpsLiteralTime {ι : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam c : ℝ} (f : NearCriticalMultipointPath z o lam)
    {fourArm : ℝ → ℝ} (hFour : Tendsto (fun R : ℝ => fourArm R*R^(5/4 : ℝ)) atTop (𝓝 c)) :
    Tendsto (gpsLiteralTime fourArm f.parameter) atTop (𝓝 (2*c*lam)) :=
  KiwiLean.R404.Triangular.tendsto_gpsLiteralTime hFour f.parameter_limit

#print axioms tendsto_gpsLiteralTime

end KiwiLean.R404.Triangular
