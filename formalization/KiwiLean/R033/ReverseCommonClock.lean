import KiwiLean.R033.PrefixClock
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! The common right-end section uses a vanishing *positive* allowance
on the outgoing semi-infinite extension. Demanding the right prefix
stay negative for an infinite log interval would have zero mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Real
def goodReverseSuffix (s hi J D η:ℝ)(f y:ℝ→ℝ):Prop:=
    (∀t∈Icc s hi,|y t|≤D*exp (-η*|t-s|)) ∧
    (∀t∈Icc (s-J) s,y t≤f t+D) ∧
    (∀t,t≤s-J→y t≤f t-exp ((t-s)/2))

theorem reverse_clock_feasible {D η J:ℝ}(dp:0≤D)(ep:0<η)(jp:0≤J):
   ∃L:ℝ,0≤L ∧ ∀{s hi:ℝ}(f g y:ℝ→ℝ),(∀t∈Icc s hi,0≤f t)→
     (∀t∈Icc s hi,g t≤f t-prefixCoat D η s t)→
     (∀t∈Icc (s-J) (s+L),g t≤-D)→(∀t,t≤s-J→g t≤exp ((t-s)/2))→
     goodReverseSuffix s hi J D η f y→∀t,t≤hi→g t+y t≤f t:=by
  let L:=log (1+D)/η
  have cp:0<1+D:=by linarith
  have lp:0≤L:=div_nonneg (log_nonneg (by linarith)) ep.le
  have p:D*exp (-η*L)≤1:=by
    have e:-η*L= -log (1+D):=by dsimp only [L];field_simp [ep.ne']
    rw [e,exp_neg,exp_log cp,←div_eq_mul_inv,div_le_one cp];linarith
  refine ⟨L,lp,?_⟩
  intro s hi f g y fp G strip tail Y t th
  by_cases far:t≤s-J
  · linarith only [tail t far,Y.2.2 t far]
  by_cases early:t≤s
  · have H:=strip t ⟨le_of_not_ge far,early.trans (le_add_of_nonneg_right lp)⟩
    linarith only [H,Y.2.1 t ⟨le_of_not_ge far,early⟩]
  have st:s≤t:=le_of_not_ge early
  have yy: y t≤D*exp (-η*|t-s|):=(le_abs_self _).trans (Y.1 t ⟨st,th⟩)
  by_cases near:t≤s+L
  · have eq:exp (-η*|t-s|)≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ep.le) (abs_nonneg _))
    have cap:=yy.trans (mul_le_of_le_one_right dp eq)
    linarith only [strip t ⟨(sub_le_self _ jp).trans st,near⟩,cap,fp t ⟨st,th⟩]
  · have d:L≤|t-s|:=by rw [abs_of_nonneg (sub_nonneg.mpr st)];linarith only [le_of_not_ge near]
    have bound:D*exp (-η*|t-s|)≤1:=(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left d (neg_nonpos.mpr ep.le))) dp).trans p
    have H:=G t ⟨st,th⟩
    rw [prefixCoat,min_eq_right bound] at H
    linarith only [H,yy]
#print axioms reverse_clock_feasible
end KiwiLean.R033
