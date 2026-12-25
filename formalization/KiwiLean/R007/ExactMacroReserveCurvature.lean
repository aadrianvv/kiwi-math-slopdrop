import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic
/-! The exact macroscopic Boltzmann volatility is outside the two-dimensional
space of Gaussian charges exported to the exterior of a packet.  The
non-membership is in the almost-everywhere sense, not merely pointwise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroReserve
open Set Filter MeasureTheory Real
open scoped Topology

def thermalSD (x:ℝ):ℝ:=x/(2*sinh (x/2))

theorem global_identity_impossible (A B:ℝ):
    ¬∀x:ℝ, x^2=(A*x+B)*(2*sinh (x/2)):=by
  intro H
  let h:=sinh (1/2:ℝ)
  let c:=cosh (1/2:ℝ)
  have hp:0<h:=sinh_pos_iff.mpr (by norm_num)
  have cp:1<c:=one_lt_cosh.mpr (by norm_num)
  have q₁:=H 1
  have q₂:=H (-1)
  have q₃:=H 2
  have H1:(1:ℝ)=(A+B)*(2*h):=by simpa only [one_pow,mul_one] using q₁
  have H2:(1:ℝ)=(-A+B)*(-(2*h)):=by
    norm_num only [neg_sq,one_pow,mul_neg,mul_one] at q₂
    simpa only [neg_div,Real.sinh_neg,mul_neg] using q₂
  have H3:(4:ℝ)=(2*A+B)*(4*h*c):=by
    have e:sinh (1:ℝ)=2*h*c:=by
      convert Real.sinh_two_mul (1/2:ℝ) using 1; norm_num
    rw [show (2:ℝ)/2=1 by norm_num,e] at q₃
    nlinarith only [q₃]
  have Bh:B*h=0:=by nlinarith only [H1,H2]
  have B0:B=0:=(mul_eq_zero.mp Bh).resolve_right (ne_of_gt hp)
  rw[B0,add_zero] at H1 H3
  have E: (1:ℝ)=2*A*h:=by linarith only [H1]
  nlinarith only [congrArg (fun y:ℝ=>4*y*c) E,H3,cp]

theorem volatility_distinct_ae {l u:ℝ}(lp:0<l)(lu:l<u)(A B:ℝ):
    ¬ (fun x:ℝ=>thermalSD x) =ᵐ[volume.restrict (Ioo l u)] fun x=>A+B/x:=by
  intro H
  let f:=fun x:ℝ=>x^2
  let g:=fun x:ℝ=>(A*x+B)*(2*sinh (x/2))
  have fa:AnalyticOnNhd ℝ f univ:=by dsimp only[f];fun_prop
  have ga:AnalyticOnNhd ℝ g univ:=by
    intro x _
    have t:AnalyticAt ℝ (fun y:ℝ=>y/2) x:=by fun_prop
    have q:AnalyticAt ℝ (fun y:ℝ=>sinh (y/2)) x:=Real.analyticAt_sinh.comp t
    have k:AnalyticAt ℝ (fun y:ℝ=>A*y+B) x:=by fun_prop
    exact k.mul (analyticAt_const.mul q)
  have ae : f =ᵐ[volume.restrict (Ioo l u)] g:=by
    filter_upwards [H,ae_restrict_mem (μ:=volume) (s:=Ioo l u) measurableSet_Ioo] with x hx hI
    have xp:=lp.trans hI.1
    have hs:sinh (x/2)≠0:=sinh_ne_zero.mpr (by positivity)
    dsimp only [thermalSD] at hx
    field_simp [xp.ne',hs] at hx
    dsimp only [f,g]
    nlinarith only [hx]
  have point:=Measure.eqOn_Ioo_of_ae_eq volume ae
    (fa.continuousOn.mono (subset_univ _)) (ga.continuousOn.mono (subset_univ _))
  have z:(l+u)/2∈Ioo l u:=⟨by linarith,by linarith⟩
  have near:f =ᶠ[𝓝 ((l+u)/2)] g:=by
    filter_upwards [isOpen_Ioo.mem_nhds z] with x hx using point hx
  have all:=fa.eq_of_eventuallyEq ga near
  exact global_identity_impossible A B (fun x=>congrFun all x)

/-- Two fixed positive-width subintervals cover every admissible dyadic
packet scale. The positive residual variance may consequently be chosen
from just two nonzero numbers for each fixed macroscopic cutoff. -/
theorem two_fixed_reserves {a r:ℝ}(ap:0<a)(l:a/8≤r)(u:r≤a/4):
    (Ioo (a/5) (6*a/25) ⊆ Ioo r (2*r) ∧ a/5<6*a/25) ∨
    (Ioo (7*a/25) (a/3) ⊆ Ioo r (2*r) ∧ 7*a/25<a/3):=by
  by_cases h:r≤3*a/16
  · left;constructor
    · intro x ⟨hl,hu⟩;constructor<;>linarith
    · linarith
  · right;constructor
    · intro x ⟨hl,hu⟩;constructor<;>linarith
    · linarith

#print axioms volatility_distinct_ae
#print axioms two_fixed_reserves
end KiwiLean.R007.BlockFourier.MacroReserve
