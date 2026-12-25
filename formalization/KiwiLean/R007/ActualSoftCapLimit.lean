import KiwiLean.R007.CommonSoftCapRate
import KiwiLean.R007.UnmarkedCapError
import KiwiLean.R007.SoftCapLimitAlgebra
import KiwiLean.R007.ShiftedRateLimit
import KiwiLean.R007.SoftScaleBounds
/-! A nonzero leading amplitude for every fixed exponentially decaying
soft wall on the genuine finite white-noise sheet. The decay rate is
shared with the hard event; no unknown cap limits are postulated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem actual_soft_prefactors {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃θ C:ℝ,0≤θ ∧ 0<C ∧
      Tendsto (fun t=>exp (θ*t)*P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C) ∧
      ∀D η:ℝ,0≤D → 0<η → ∃ d:ℝ,0<d ∧ Tendsto (fun t=>exp (θ*t)*softMass P J t D η) atTop (𝓝 d) := by
  obtain ⟨θ,C,θ0,Cpos,hard,cap⟩:=common_soft_cap_rate law
  refine ⟨θ,C,θ0,Cpos,hard,?_⟩;intro D η hD hη
  let Z := fun t => exp (θ*t)*softMass P J t D η
  obtain ⟨M,UM⟩:=soft_scale_bounds law hD hη Cpos hard
  obtain ⟨c,hc,older⟩:=soft_vs_caps law hη
  obtain ⟨u,hu,newer⟩:=unmarked_cap_error law
  let e (n:ℕ) : ℝ := 1/((n:ℝ)+2)
  let p (n:ℕ) := independentPinMass 0 (e n)
  let q := exp (-η)
  have qpos : 0<q := exp_pos _
  have qsmall : q<1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  let tail := fun n:ℕ=>exp (c*D*q^n/(1-q))
  let pin := fun n:ℕ=>u*e n
  have en (n:ℕ) : 0<e n := by dsimp [e];positivity
  have ehalf (n:ℕ) : e n≤1/2 := by dsimp [e];exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have elim:Tendsto e atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
  have plim:Tendsto pin atTop (𝓝 0) := by simpa only [pin,mul_zero] using elim.const_mul u
  have tlim:Tendsto tail atTop (𝓝 1) := by
    have g:=((tendsto_pow_atTop_nhds_zero_of_lt_one qpos.le qsmall).const_mul (c*D)).div_const (1-q)
    simpa only [tail,Function.comp_def,mul_zero,zero_div,exp_zero] using g.rexp
  let A (n:ℕ) (t:ℝ):=exp (θ*t)*cappedMass P J n (t-2*n) D η
  let B (n:ℕ) (t:ℝ):=exp (θ*t)*P.real (whiteCapProxy J n D η (e n) (t-2*n))/p n
  choose k hk Hk using (fun n:ℕ=>cap n (Nat.cast_nonneg _) D η (e n))
  let b:=fun n:ℕ=>exp (θ*(2*n))*k n/p n
  have lb:0≤b 0 := div_nonneg (mul_nonneg (exp_pos _).le (hk 0)) (independentPinMass_pos (en 0)).le
  have limB (n:ℕ):Tendsto (B n) atTop (𝓝 (b n)) := shifted_scaled_limit (Hk n) n (p n)
  have bounds (n:ℕ) : ∀ᶠ t in atTop,A n t≤Z t ∧ Z t≤tail n*A n t ∧ 0≤A n t-B n t ∧ A n t-B n t≤pin n*A n t := by
    filter_upwards [eventually_ge_atTop (2*(n:ℝ)),eventually_ge_atTop (1:ℝ)] with t ht ht'
    let S:=t-2*(n:ℝ)
    have hs:0≤S:=sub_nonneg.mpr ht
    have tot:(n:ℝ)+S+n=t := by dsimp [S];ring
    have htt:1≤(n:ℝ)+S+n:=tot.symm ▸ ht'
    obtain ⟨ll,lr⟩:=older hD hs n htt
    rw [tot] at ll lr
    obtain ⟨pl,pu⟩:=newer (η:=η) (Nat.cast_nonneg n) hs hD htt (en n) (ehalf n)
    let scale:=exp (θ*t)
    have sp:0≤scale:=(exp_pos _).le
    have l := mul_le_mul_of_nonneg_left ll sp
    have r := mul_le_mul_of_nonneg_left lr sp
    have z := mul_nonneg sp pl
    have a := mul_le_mul_of_nonneg_left pu sp
    change scale*cappedMass P J n S D η≤scale*softMass P J t D η ∧
      scale*softMass P J t D η≤tail n*(scale*cappedMass P J n S D η) ∧
      0≤scale*cappedMass P J n S D η-scale*P.real (whiteCapProxy J n D η (e n) S)/p n ∧
      scale*cappedMass P J n S D η-scale*P.real (whiteCapProxy J n D η (e n) S)/p n≤pin n*(scale*cappedMass P J n S D η)
    rw [mul_div_assoc]
    refine ⟨l,?_,?_,?_⟩
    · exact r.trans_eq (by dsimp [tail,q];ring)
    · simpa only [mul_sub] using z
    · simpa only [mul_sub] using a.trans_eq (by dsimp [pin];ring)
  obtain ⟨d,hd,_⟩:=soft_cap_limit_algebra (Z:=Z) (A:=A) (B:=B) lb limB (UM.mono fun _ h=>h.2) tlim plim
    (fun n=>one_le_exp (div_nonneg (mul_nonneg (mul_nonneg hc hD) (pow_nonneg qpos.le _)) (sub_nonneg.mpr qsmall.le))) (fun n=>mul_nonneg hu (en n).le) bounds
  exact ⟨d,(half_pos Cpos).trans_le (ge_of_tendsto hd (UM.mono fun _ h=>h.1)),hd⟩
#print axioms actual_soft_prefactors
end KiwiLean.R007.Gaussian
