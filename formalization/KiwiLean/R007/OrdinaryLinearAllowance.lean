import KiwiLean.R007.OrdinaryIntegerEscape
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! An arbitrary negative tolerance for a genuine common-side
comparison is an affine function *before* taking the square-root space
normalization. In particular it adds no interpolation error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set

theorem terminal_slope_decay {η y N:ℝ}(e:0≤η)(eh:η≤1/2)(yp:0<y)(yn:y≤N):
    sqrt y/sqrt N ≤ exp (-η*endDepth (log N) (log y)):=by
  have np:=yp.trans_le yn
  rw [sqrt_eq_rpow,sqrt_eq_rpow,rpow_def_of_pos yp,rpow_def_of_pos np,←exp_sub,exp_le_exp]
  have h:=mul_le_mul_of_nonneg_left (min_le_right (log y) (log N-log y)) e
  have z:=mul_nonneg (sub_nonneg.mpr (log_le_log yp yn)) (sub_nonneg.mpr eh)
  unfold endDepth
  nlinarith only [h,z]

theorem relaxed_queried_control {Ω:Type*}{m:ℕ}(mp:0<m){η w R:ℝ}(en:0≤η)(eh:η≤1/2)
    (wp:0≤w)(Rp:0≤R)(G:ℕ→Ω→ℝ)(U:ℝ→Ω→ℝ)(Q:Set ℝ) :
    {z|∀k:ℕ,1≤k→k≤m+1→G k z≤R*(k:ℝ)/sqrt ((m:ℝ)+1)} \
      queriedSoftWall m η ((2*exp (η*log 2)+1)*w+R) U Q ⊆
      integerCouplingBad m η w G U ∪ queriedInterpolationBad m η w U Q:=by
  intro z hz
  classical
  by_contra hb
  have e0:z∉integerCouplingBad m η w G U:=fun h=>hb (Or.inl h)
  have e1:z∉queriedInterpolationBad m η w U Q:=fun h=>hb (Or.inr h)
  apply hz.2
  intro y hy hQ
  obtain ⟨k,kp,km,lo,hi⟩:=physical_cell_cover mp hy
  let c:=R/sqrt ((m:ℝ)+1)
  let V:=fun d:ℝ=>U d z-c*sqrt d
  let H:=fun l:ℕ=>G l z-c*l
  have un (d:ℝ)(d0:0≤d):sqrt d*V d=sqrt d*U d z-c*d:=by
    dsimp only [V];rw [mul_sub,show sqrt d*(c*sqrt d)=c*(sqrt d)^2 by ring,sq_sqrt d0]
  have s (l:ℕ)(lp:1≤l)(lm:l≤m+1):H l≤0:=by
    have B:=hz.1 l lp lm;dsimp only [H,c];linarith only [B,show R*l/sqrt ((m:ℝ)+1)=R/sqrt ((m:ℝ)+1)*l by ring]
  have e (l:ℕ)(lp:1≤l)(lm:l≤m+1):
      |sqrt (l:ℝ)*V l-H l|≤sqrt (l:ℝ)*w*exp (-η*endDepth (log ((m:ℝ)+1)) (log (l:ℝ))):=by
    rw [un _ (Nat.cast_nonneg _)]
    simp only [H,sub_sub_sub_cancel_right]
    exact le_of_not_gt (fun h=>e0 ⟨l,lp,lm,h⟩)
  have raw:=le_of_not_gt (fun h=>e1 ⟨k,kp,km,y,⟨lo,hi⟩,hQ,h⟩)
  have seam:|sqrt y*V y-(((k:ℝ)+1-y)*sqrt (k:ℝ)*V k+(y-k)*sqrt ((k:ℝ)+1)*V ((k:ℝ)+1))|≤
      sqrt y*w*exp (-η*endDepth (log ((m:ℝ)+1)) (log y)):=by
    rw [mul_assoc,mul_assoc (y-(k:ℝ)),un _ (zero_le_one.trans hy.1),un _ (Nat.cast_nonneg _),un _ (by positivity)]
    convert raw using 2; ring
  have E:=e (k+1) (by omega) (by omega)
  push_cast at E
  have B:=integer_signs_control_cell (log ((m:ℝ)+1)) η w en wp k kp lo hi
    (s k kp (by omega)) (s (k+1) (by omega) (by omega)) (e k kp (by omega)) E seam
  have t:=mul_le_mul_of_nonneg_left (terminal_slope_decay en eh (zero_lt_one.trans_le hy.1) hy.2) Rp
  have C:c*sqrt y=R*(sqrt y/sqrt ((m:ℝ)+1)):=by dsimp only [c];ring
  change U y z-c*sqrt y≤_ at B
  rw [C] at B
  change U y z≤((2*exp (η*log 2)+1)*w+R)*_
  linarith only [B,t,add_mul ((2*exp (η*log 2)+1)*w) R (exp (-η*endDepth (log ((m:ℝ)+1)) (log y)))]

#print axioms terminal_slope_decay
#print axioms relaxed_queried_control
end KiwiLean.R007.Gaussian
