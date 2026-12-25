import KiwiLean.R007.ShellGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-! A deterministic interpolation lemma for the same physical sample:
integer signs give the continuous soft wall, except for the integer
coupling errors and the actual single-cell interpolation defect.
The gap is unscaled before interpolation; all three errors are priced
on their own normalized physical scales. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set
open scoped Topology

theorem depth_lipschitz (T a b:ℝ):|endDepth T a-endDepth T b|≤|a-b|:=by
  unfold endDepth
  have E:a≤b+|a-b|:=by linarith only [le_abs_self (a-b)]
  have F:T-a≤T-b+|a-b|:=by linarith only [neg_le_abs (a-b)]
  have G:b≤a+|a-b|:=by linarith only [neg_le_abs (a-b)]
  have H:T-b≤T-a+|a-b|:=by linarith only [le_abs_self (a-b)]
  have P := min_le_min E F
  have Q := min_le_min G H
  rw [min_add_add_right] at P Q
  exact abs_le.mpr ⟨by linarith only [Q],by linarith only [P]⟩

theorem log_cell_distance (k:ℕ)(kp:0<k){y:ℝ}(lo:(k:ℝ)≤y)(hi:y≤(k:ℝ)+1):
    |log (k:ℝ)-log y|≤log 2 ∧ |log ((k:ℝ)+1)-log y|≤log 2:=by
  have a:0<(k:ℝ):=by exact_mod_cast kp
  have ap:1≤(k:ℝ):=by exact_mod_cast kp
  have yp:0<y:=a.trans_le lo
  have b:0<(k:ℝ)+1:=by positivity
  have Y:y≤(k:ℝ)*2:=by linarith only [hi,ap]
  have Z:(k:ℝ)+1≤y*2:=by linarith only [lo,ap]
  have U:=log_le_log yp Y
  have V:=log_le_log b Z
  rw [log_mul a.ne' (by norm_num: (2:ℝ)≠0)] at U
  rw [log_mul yp.ne' (by norm_num: (2:ℝ)≠0)] at V
  have lx:=log_le_log a lo
  have ly:=log_le_log yp hi
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem cell_barrier_weights (T η:ℝ)(en:0≤η)(k:ℕ)(kp:0<k){y:ℝ}
    (lo:(k:ℝ)≤y)(hi:y≤(k:ℝ)+1):
    exp (-η*endDepth T (log (k:ℝ)))≤exp (η*log 2)*exp (-η*endDepth T (log y)) ∧
    exp (-η*endDepth T (log ((k:ℝ)+1)))≤exp (η*log 2)*exp (-η*endDepth T (log y)):=by
  obtain ⟨H,K⟩:=log_cell_distance k kp lo hi
  have bound (x:ℝ)(hx:|log x-log y|≤log 2):
      exp (-η*endDepth T (log x))≤exp (η*log 2)*exp (-η*endDepth T (log y)):=by
    rw [←exp_add]
    apply exp_le_exp.mpr
    have d:|endDepth T (log x)-endDepth T (log y)|≤log 2:=(depth_lipschitz T _ _).trans hx
    have g: endDepth T (log y)-endDepth T (log x)≤log 2:=by
      linarith only [(abs_le.mp d).1]
    nlinarith only [mul_le_mul_of_nonneg_left g en]
  exact ⟨bound _ H,bound _ K⟩

theorem integer_signs_control_cell (T η w:ℝ)(en:0≤η)(wp:0≤w)
    (k:ℕ)(kp:0<k){y:ℝ}(lo:(k:ℝ)≤y)(hi:y≤(k:ℝ)+1)
    {g0 g1 u0 u1 u:ℝ}(g0n:g0≤0)(g1n:g1≤0)
    (err0:|sqrt (k:ℝ)*u0-g0|≤sqrt (k:ℝ)*w*exp (-η*endDepth T (log (k:ℝ))))
    (err1:|sqrt ((k:ℝ)+1)*u1-g1|≤sqrt ((k:ℝ)+1)*w*exp (-η*endDepth T (log ((k:ℝ)+1))))
    (seam:|sqrt y*u-(((k:ℝ)+1-y)*sqrt (k:ℝ)*u0+
         (y-k)*sqrt ((k:ℝ)+1)*u1)|≤sqrt y*w*exp (-η*endDepth T (log y))):
    u≤(2*exp (η*log 2)+1)*w*exp (-η*endDepth T (log y)):=by
  have a:0<(k:ℝ):=by exact_mod_cast kp
  have ap:1≤(k:ℝ):=by exact_mod_cast kp
  have yp:0<y:=a.trans_le lo
  have r:0≤(k:ℝ)+1-y:=sub_nonneg.mpr hi
  have s:0≤y-k:=sub_nonneg.mpr lo
  let B:=exp (η*log 2)
  let A:=exp (-η*endDepth T (log y))
  have pB:0<B:=exp_pos _
  have pA:0<A:=exp_pos _
  obtain ⟨Q0,Q1⟩:=cell_barrier_weights T η en k kp lo hi
  have rt0:sqrt (k:ℝ)≤2*sqrt y:=
    (sqrt_le_sqrt lo).trans (by linarith [sqrt_nonneg y])
  have rt1:sqrt ((k:ℝ)+1)≤2*sqrt y:=by
    have a1:(k:ℝ)+1≤4*y:=by linarith only [lo,ap]
    apply (sqrt_le_sqrt a1).trans_eq
    rw [sqrt_mul (by norm_num:(4:ℝ)≥0),show sqrt (4:ℝ)=2 by norm_num]
  have b0:sqrt (k:ℝ)*u0≤2*sqrt y*w*B*A:=by
    have H:=le_trans (le_abs_self (sqrt (k:ℝ)*u0-g0)) err0
    have L:sqrt (k:ℝ)*u0≤sqrt (k:ℝ)*w*exp (-η*endDepth T (log (k:ℝ))):=by linarith
    apply L.trans
    change sqrt (k:ℝ)*w*exp (-η*endDepth T (log (k:ℝ)))≤_
    calc _≤(2*sqrt y)*w*exp (-η*endDepth T (log (k:ℝ))):=by gcongr
         _≤(2*sqrt y)*w*(B*A):=by gcongr
         _=_:=by ring
  have b1:sqrt ((k:ℝ)+1)*u1≤2*sqrt y*w*B*A:=by
    have H:=le_trans (le_abs_self (sqrt ((k:ℝ)+1)*u1-g1)) err1
    have L:sqrt ((k:ℝ)+1)*u1≤sqrt ((k:ℝ)+1)*w*exp (-η*endDepth T (log ((k:ℝ)+1))):=by linarith
    apply L.trans
    calc _≤(2*sqrt y)*w*exp (-η*endDepth T (log ((k:ℝ)+1))):=by gcongr
         _≤(2*sqrt y)*w*(B*A):=by gcongr
         _=_:=by ring
  have I:((k:ℝ)+1-y)*sqrt (k:ℝ)*u0+(y-k)*sqrt ((k:ℝ)+1)*u1≤
       2*sqrt y*w*B*A:=by
    calc _= ((k:ℝ)+1-y)*(sqrt (k:ℝ)*u0)+(y-k)*(sqrt ((k:ℝ)+1)*u1):=by ring
         _≤((k:ℝ)+1-y)*(2*sqrt y*w*B*A)+(y-k)*(2*sqrt y*w*B*A):=by gcongr
         _=_:=by ring
  have S:= (le_abs_self _).trans seam
  apply (mul_le_mul_iff_right₀ (sqrt_pos.mpr yp)).mp
  change sqrt y*u≤sqrt y*((2*B+1)*w*A)
  calc sqrt y*u≤2*sqrt y*w*B*A+sqrt y*w*A:=by linarith only [S,I]
       _=_:=by ring

#print axioms integer_signs_control_cell
end KiwiLean.R007.Gaussian
