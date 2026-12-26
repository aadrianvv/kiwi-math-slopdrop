import KiwiLean.R033.DistanceShells
/-! Width-independent early-to-late clock choices in the Kac good
suffix construction. The far cap is negative down to frequency zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real Set
def prefixCoat (D η s t:ℝ):ℝ:=min 1 (D*exp (-η*|t-s|))
def goodSuffix (lo s J D η:ℝ)(f y:ℝ→ℝ):Prop:=
  (∀t∈Icc lo s,|y t|≤D*exp (-η*|t-s|)) ∧
  (∀t∈Icc s (s+J),y t≤f t+D) ∧ (∀t,s+J≤t→y t≤f t)
def commonClock (lo s L C:ℝ)(f g:ℝ→ℝ)(D η:ℝ):Prop:=
  (∀t∈Icc lo s,g t≤f t-prefixCoat D η s t) ∧
  (∀t,s-L≤t→g t≤ -C*sqrt (2*exp (s-t)))

theorem common_clock_feasible {D η J:ℝ}(dp:0≤D)(ep:0<η):
    ∃L C:ℝ,0≤L ∧ 0≤C ∧ ∀{lo s:ℝ}(f g y:ℝ→ℝ),(∀t∈Icc lo s,0≤f t)→
    commonClock lo s L C f g D η→goodSuffix lo s J D η f y→∀t,lo≤t→g t+y t≤f t:=by
  let L:=log (1+D)/η
  let C:=D/sqrt (2*exp (-J))
  have p:0<1+D:=by linarith
  have lp:0≤L:=div_nonneg (log_nonneg (by linarith:1≤1+D)) ep.le
  have z0:0<sqrt (2*exp (-J)):=sqrt_pos.mpr (by positivity)
  have cp:0≤C:=div_nonneg dp z0.le
  have dcap:D*exp (-η*L)≤1:=by
    have e:-η*L= -log (1+D):=by dsimp only [L];field_simp [ep.ne']
    rw [e,exp_neg,exp_log p,←div_eq_mul_inv,div_le_one p]
    linarith
  refine ⟨L,C,lp,cp,?_⟩
  intro lo s f g y fp G Y t tl
  by_cases late:s-L≤t
  · have g1:=G.2 t late
    have gt:g t≤0:=g1.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp) (sqrt_nonneg _))
    by_cases final:s+J≤t
    · linarith only [gt,Y.2.2 t final]
    · have low: -J≤s-t:=by linarith only [le_of_not_ge final]
      have m:sqrt (2*exp (-J))≤sqrt (2*exp (s-t)):=sqrt_le_sqrt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr low) (by norm_num))
      have gd:g t≤ -D:=g1.trans (by
        have E:=mul_le_mul_of_nonpos_left m (neg_nonpos.mpr cp)
        have eq:(-C)*sqrt (2*exp (-J))= -D:=by dsimp only [C];field_simp [z0.ne']
        exact E.trans_eq eq)
      by_cases ts:t≤s
      · have ee:exp (-η*|t-s|)≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ep.le) (abs_nonneg _))
        have bound: y t≤D:=(le_abs_self _).trans ((Y.1 t ⟨tl,ts⟩).trans (mul_le_of_le_one_right dp ee))
        linarith only [gd,bound,fp t ⟨tl,ts⟩]
      · linarith only [gd,Y.2.1 t ⟨le_of_not_ge ts,le_of_not_ge final⟩]
  · have ts:t≤s:=by linarith only [lt_of_not_ge late,lp]
    have big:L≤|t-s|:=by rw [abs_of_nonpos (sub_nonpos.mpr ts)];linarith only [lt_of_not_ge late]
    have cost:D*exp (-η*|t-s|)≤1:=(mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left big (neg_nonpos.mpr ep.le))) dp).trans dcap
    have g1:=G.1 t ⟨tl,ts⟩
    rw [prefixCoat,min_eq_right cost] at g1
    linarith only [g1,le_abs_self (y t),Y.1 t ⟨tl,ts⟩]
#print axioms common_clock_feasible
end KiwiLean.R033
