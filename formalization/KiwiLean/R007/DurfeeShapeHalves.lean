import KiwiLean.R007.DurfeeShapeDomination
/-! Both halves of the genuine untruncated side distribution converge
pointwise after mode normalization and the original square-root rescaling. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

theorem tends_of_error {f v:ℕ→ℝ} {a:ℝ} (zero:Tendsto v atTop (𝓝 0))
    (er:∀ᶠ n in atTop,|f n-a|≤v n):Tendsto f atTop (𝓝 a):=by
  apply Metric.tendsto_nhds.mpr;intro ε ep
  filter_upwards [er,zero.eventually_lt_const ep] with n h hn
  simpa only [Real.dist_eq] using h.trans_lt hn

theorem normalized_side_halves (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop)
    {x:ℝ} (hx:0≤x):
    Tendsto (fun n=>rightScaled (M n) (P n) x) atTop (𝓝 (exp (-2*x^2))) ∧
    Tendsto (fun n=>leftScaled (M n) (P n) x) atTop (𝓝 (exp (-2*x^2))) := by
  let s n:=sqrt (M n)
  let q n:=expTilt (M n) (P n)
  let m n:=sideMode (q n)
  let j n:=⌊x*s n⌋₊
  let r n:=m n+j n
  let l n:=m n-(j n+1)
  have st:Tendsto s atTop atTop:=Real.tendsto_sqrt_atTop.comp large
  have inv:Tendsto (fun n=>1/s n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop st
  have sp n:0<s n:=Real.sqrt_pos.mpr (P n)
  have ss n:(s n)^2=M n:=Real.sq_sqrt (P n).le
  have B:0<b:=Real.log_pos (by norm_num)
  have fl n:(j n:ℝ)≤x*s n ∧ x*s n<(j n:ℝ)+1:=
    ⟨Nat.floor_le (mul_nonneg hx (sp n).le),Nat.lt_floor_add_one _⟩
  have mode n:|(m n:ℝ)-M n*b|<1:=durfee_mode_location _ (P n)
  have mc:Tendsto (fun n=>loc (M n) (m n)) atTop (𝓝 0):=by
    apply tends_of_error inv;filter_upwards with n
    change |((m n:ℝ)-M n*b)/s n-0|≤1/s n
    rw [sub_zero,abs_div,abs_of_pos (sp n)]
    exact div_le_div_of_nonneg_right (mode n).le (sp n).le
  have jc:Tendsto (fun n=>(j n:ℝ)/s n) atTop (𝓝 x):=by
    apply tends_of_error inv;filter_upwards with n
    rw [show (j n:ℝ)/s n-x=((j n:ℝ)-x*s n)/s n by field_simp [(sp n).ne'],abs_div,abs_of_pos (sp n)]
    apply div_le_div_of_nonneg_right _ (sp n).le
    exact abs_le.mpr ⟨by linarith only [(fl n).2],by linarith only [(fl n).1]⟩
  have ok:∀ᶠ n in atTop,j n+1≤m n:=by
    filter_upwards [st.eventually_ge_atTop ((x+2)/b),st.eventually_ge_atTop 1] with n h h1
    have H:=mul_le_mul_of_nonneg_right h B.le
    rw [div_mul_cancel₀ _ B.ne'] at H
    have T:=mul_le_mul_of_nonneg_right H (sp n).le
    have V:=(abs_lt.mp (mode n)).1
    have W:=fl n
    have K:(j n:ℝ)+1≤(m n:ℝ):=by
      nlinarith only [T,h1,V,W.1,congrArg (fun z:ℝ=>z*b) (ss n)]
    exact_mod_cast K
  have rc:Tendsto (fun n=>loc (M n) (r n)) atTop (𝓝 x):=by
    have K:=(mc.add jc)
    rw [zero_add] at K
    apply K.congr';filter_upwards with n
    dsimp only [r,loc,s];push_cast;ring
  have lc:Tendsto (fun n=>loc (M n) (l n)) atTop (𝓝 (-x)):=by
    have K:=mc.sub (jc.add inv)
    rw [add_zero,zero_sub] at K
    apply K.congr';filter_upwards [ok] with n hn
    dsimp only [l,loc,s];rw [Nat.cast_sub hn,Nat.cast_add_one];ring
  have RR:=side_relative_gaussian M P large r m rc mc
  have LL:=side_relative_gaussian M P large l m lc mc
  simp only [zero_pow (by decide : 2≠0),sub_zero,neg_sq] at RR LL
  constructor
  · apply RR.congr';filter_upwards with n
    change (sideLaw (q n)).real {r n}/(sideLaw (q n)).real {m n}=_;rw [sideLaw_atom,sideLaw_atom,div_div_div_cancel_right₀ (normalizer_pos _).ne'];rfl
  · apply LL.congr';filter_upwards [ok] with n hn
    change (sideLaw (q n)).real {l n}/(sideLaw (q n)).real {m n}=_;rw [sideLaw_atom,sideLaw_atom,div_div_div_cancel_right₀ (normalizer_pos _).ne']
    change _=if j n+1≤m n then _ else 0
    rw [ite_eq_left hn]

#print axioms normalized_side_halves
end KiwiLean.R007.SideCLT
