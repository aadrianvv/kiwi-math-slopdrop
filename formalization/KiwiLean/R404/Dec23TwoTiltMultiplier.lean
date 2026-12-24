import KiwiLean.R404.Dec23AnimalCentral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! An exact two-tilt multiplier for finite animals. Keeping the
factor |u|/t on every error term (including highly atypical boundaries)
is essential for genuine uniform, unregularized relative Lipschitz
stability, rather than a fixed additive power error. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AnimalTilt
open Real Set

private theorem abs_exp_sub_one (y:ℝ): |Real.exp y-1|≤Real.exp |y|-1 := by
  rcases le_or_gt 0 y with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (sub_nonneg.mpr (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr h))]
  · rw [abs_of_neg h,abs_of_nonpos (sub_nonpos.mpr (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr h.le))]
    linarith only [Real.add_one_le_exp y,Real.add_one_le_exp (-y)]

private theorem exp_chord {h B:ℝ} (h0:0≤h) (h1:h≤1):
    Real.exp (h*B)-1≤h*Real.exp B := by
  have convex: Real.exp ((1-h)*0+h*B)≤(1-h)*Real.exp 0+h*Real.exp B :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr h1) h0 (by ring)
  rw [mul_zero,zero_add,Real.exp_zero,mul_one] at convex
  linarith only [convex,h0]

theorem ratio_relative_lipschitz {n m:ℕ} (hm:m≤9*n) {u t:ℝ}
    (tp:0<t) (th:t≤1/2) (ut:|u|≤t):
    |ratio n m u-1| ≤ (|u|/t)*Real.exp (40*(n:ℝ)*t^2)*(ratio n m t+ratio n m (-t)) := by
  let d:ℝ:=(n:ℝ)-(m:ℝ)
  let h:=|u|/t
  let B:=|d| *t+20*(n:ℝ)*t^2
  have h0:0≤h:=div_nonneg (abs_nonneg _) tp.le
  have h1:h≤1:=(div_le_one tp).2 ut
  have ht:h*t=|u|:=div_mul_cancel₀ _ tp.ne'
  have uu:u^2≤|u| *t:=by
    calc u^2=|u| *|u|:=by rw [←pow_two,sq_abs]
         _≤_:=mul_le_mul_of_nonneg_left ut (abs_nonneg _)
  have cost:20*(n:ℝ)*u^2 ≤ h*(20*(n:ℝ)*t^2):=by
    calc _≤20*(n:ℝ)*(|u| *t):=mul_le_mul_of_nonneg_left uu (by positivity)
         _=h*(20*(n:ℝ)*t^2):=by rw [←ht];ring
  have main:d*u≤h*(|d| *t):=by
    calc _≤|d*u|:=le_abs_self _
         _=_:=by rw [abs_mul,←ht];ring
  have opp:-(d*u)≤h*(|d| *t):=by
    calc _≤|d*u|:=neg_le_abs _
         _=_:=by rw [abs_mul,←ht];ring
  have L:=log_ratio hm (ut.trans th)
  change d*u-20*(n:ℝ)*u^2≤_ ∧ _≤d*u at L
  have large:|Real.log (ratio n m u)|≤h*B:=by
    apply abs_le.mpr
    dsimp only [B]
    constructor
    · nlinarith only [L.1,opp,cost]
    · nlinarith only [L.2,main,mul_nonneg h0 (mul_nonneg (by positivity : 0≤20*(n:ℝ)) (sq_nonneg t))]
  have ru:=ratio_pos (n:=n) (m:=m) (ut.trans th)
  have start: |ratio n m u-1|≤h*Real.exp B:=by
    calc _=|Real.exp (Real.log (ratio n m u))-1|:=by rw [Real.exp_log ru]
         _≤Real.exp |Real.log (ratio n m u)|-1:=abs_exp_sub_one _
         _≤Real.exp (h*B)-1:=sub_le_sub_right (Real.exp_le_exp.mpr large) _
         _≤_:=exp_chord h0 h1
  have tt:|t|≤1/2:=by rwa [abs_of_nonneg tp.le]
  have tm:|-t|≤1/2:=by rwa [abs_neg]
  have rp:=ratio_pos (n:=n) (m:=m) tt
  have rm:=ratio_pos (n:=n) (m:=m) tm
  obtain ⟨v,hv,dv⟩:∃ v:ℝ,(v=t ∨ v= -t)∧d*v=|d| *t:=by
    rcases le_or_gt 0 d with q|q
    · exact ⟨t,Or.inl rfl,by rw [abs_of_nonneg q]⟩
    · exact ⟨-t,Or.inr rfl,by rw [abs_of_neg q];ring⟩
  have vh:|v|≤1/2:=hv.elim (fun w=>w ▸ tt) (fun w=>w ▸ tm)
  have vv:v^2=t^2:=by rcases hv with rfl|rfl <;> ring
  have rv:=ratio_pos (n:=n) (m:=m) vh
  have low: d*v-20*(n:ℝ)*t^2≤Real.log (ratio n m v):=vv ▸ (log_ratio hm vh).1
  rw [dv] at low
  have e:Real.exp B ≤ Real.exp (40*(n:ℝ)*t^2)*ratio n m v:=by
    have bar:B≤40*(n:ℝ)*t^2+Real.log (ratio n m v):=by dsimp only [B];linarith only [low]
    simpa only [Real.exp_add,Real.exp_log rv] using Real.exp_le_exp.mpr bar
  have vv':ratio n m v≤ratio n m t+ratio n m (-t):=by
    rcases hv with rfl|rfl
    · exact le_add_of_nonneg_right rm.le
    · exact le_add_of_nonneg_left rp.le
  calc _≤h*Real.exp B:=start
       _≤h*(Real.exp (40*(n:ℝ)*t^2)*(ratio n m t+ratio n m (-t))):=
          mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left vv' (Real.exp_pos _).le)) h0
       _=_:=by dsimp only [h];ring

#print axioms ratio_relative_lipschitz
end KiwiLean.R404.Triangular.AnimalTilt