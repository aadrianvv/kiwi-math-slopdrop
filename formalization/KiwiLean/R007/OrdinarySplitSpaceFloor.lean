import KiwiLean.R007.OrdinarySplitSpaceAdapter
import KiwiLean.R007.OrdinaryWindowChoice

/-! A fixed positive comparison coefficient for the genuine split-space
side law. The retained integer coupling error is an explicit input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.Switch.Low KiwiLean.R007.Switch.Low.Sharp KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low.Middle
open scoped ENNReal Topology

theorem select_fixed_floor_window (C E η:ℝ)(c0:0≤C)(ep:0<E)(ηp:0<η):
    ∃ j L:ℕ,2≤L ∧ exp (j:ℝ)≤L ∧ exp 1≤L ∧ ceiling 1≤sqrt (L:ℝ) ∧
      E*(exp (-η))^j≤1/2 ∧ C*E*(exp (-η))^j/(1-exp (-η))+1/4≤1/2:=by
  let q:=exp (-η)
  have q0:0<q:=exp_pos _
  have q1:q<1:=by dsimp [q];exact exp_lt_one_iff.mpr (by linarith)
  have p:0<4*(C+1)*E:=by positivity
  obtain ⟨j,hj⟩:=exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr q1) p) q1
  have H := (lt_div_iff₀ p).mp hj
  have pow0:0≤q^j:=pow_nonneg q0.le _
  have e0:0≤E*q^j:=mul_nonneg ep.le pow0
  have ec:0≤C*E*q^j:=mul_nonneg (mul_nonneg c0 ep.le) pow0
  have h1:E*q^j≤1/2:=by
    nlinarith only [H,ec,q0]
  have h2:C*E*q^j/(1-q)+1/4≤1/2:=by
    have I:C*E*q^j/(1-q)≤1/4:=by
      apply (div_le_iff₀ (sub_pos.mpr q1)).mpr
      nlinarith only [H,e0]
    linarith
  obtain ⟨L,l2,lj,l1,fit⟩:=exists_fixed_physical_cut_window j
  exact ⟨j,L,l2,lj,l1,fit,h1,h2⟩

theorem decaying_tolerance_floor {T t η E:ℝ}(e0:0≤E)(η0:0≤η)(ht:t∈Icc 0 T):
    E*exp (-η*endDepth T t)≤E*(exp (-η))^⌊endDepth T t⌋₊:=by
  apply mul_le_mul_of_nonneg_left _ e0
  rw [←exp_nat_mul]
  apply exp_le_exp.mpr
  have D:0≤endDepth T t:=le_min ht.1 (sub_nonneg.mpr ht.2)
  have fl:=Nat.floor_le D
  nlinarith only [mul_nonneg η0 (sub_nonneg.mpr fl)]

theorem split_sampler_floor
    {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (E η:ℝ)(ep:0<E)(ηp:0<η):
    ∃ L:ℕ, ∃ c:ℝ,0<c ∧ ∀ {X:Type}[MeasurableSpace X](V:Measure X)[IsProbabilityMeasure V]
      {d:ℕ}(_large:L*(2*L)≤d) {M:ℝ}(mp:0<M)(_md:(d:ℝ)≤M)
      (F:(Ω×Ω)×X→ArrayPair d)
      (_lawF:MeasurePreserving F ((P.prod P).prod V) (pairLaw (boltzTilt M mp) d))
      (U:ℝ→Ω→ℝ)(_meas:∀t,Measurable (U t))(_cont:∀z,Continuous (fun t=>U t z))
      (_rep:∀t∈Icc 0 (log ((d:ℝ)+1)),J (interior (log ((d:ℝ)+1)) t)=ᵐ[P] U t),
      let A:={z|∀t∈Icc 0 (log ((d:ℝ)+1)),U t z≤0}
      MeasurableSet A→
      (((P.restrict A).prod P).prod V).real
        (integerCouplingBad d η E (actualUnscaledSign M F) (fun y z=>U (log y) z.1.1))
        ≤ (1/4)*P.real A →
      c*P.real A≤BlockFourier.Temperature.signPrice mp d:=by
  obtain ⟨C,c0,S⟩:=physical_integer_to_full_floor law
  obtain ⟨j,L,Lp,lj,l1,fit,small,cost⟩:=select_fixed_floor_window C E η c0 ep ηp
  let B:=sqrt (2*(L:ℝ))
  have bp:0<B:=by dsimp [B];positivity
  let c:=markFee^2/(102400*B*((L+L:ℕ):ℝ))
  have cp:0<c:=by have hm:=markFee_pos; dsimp [c];positivity
  refine ⟨L,c,cp,?_⟩
  intro X _ V _ d large M mp md F lawF U meas cont rep A ma price
  let Q:=d/(2*L)
  obtain ⟨l0,lq,_,last,temp,cover,big,big',T1,deep⟩:=fixed_physical_cut_window j L d Lp lj l1 large md
  let q:=exp (-η)
  have q0:0<q:=exp_pos _
  have q1:q<1:=by dsimp [q];exact exp_lt_one_iff.mpr (by linarith)
  let τ:=fun t:ℝ=>E*exp (-η*endDepth (log ((d:ℝ)+1)) t)
  have tv (k:CentralIndex (L+L) (Q+Q)):log (k.val:ℝ)∈Icc 0 (log ((d:ℝ)+1)):=by
    have hk:=k.property.1
    have kp:0<(k.val:ℝ):=by exact_mod_cast (show 0<k.val by omega)
    have kl:1≤(k.val:ℝ):=by exact_mod_cast (show 1≤k.val by omega)
    have kh:(k.val:ℝ)≤d:=by exact_mod_cast k.property.2.trans last
    exact ⟨log_nonneg kl,log_le_log kp (kh.trans (by linarith))⟩
  have tail:=split_middle_tail_price P V A (K:=L+L) (H:=Q+Q) (by omega) last mp η E F U price
  have H:=S (P.prod V) mp l0 lq fit last temp bp cover big big' (splitAssocSampler F)
    (split_assoc_law P V mp F lawF) U (fun _=>0) τ (q:=q) (E:=E) (D:=0) (W:=1/4) (j:=j)
    T1 q0 q1 ep (by norm_num) (by simpa only [zero_add,q] using small)
    (by simpa only [zero_add,q] using cost) meas cont rep continuous_const
    (by intro t _;exact ⟨le_rfl,by rw [zero_mul]⟩)
    (fun k=>deep k.val k.property.1 k.property.2)
    (fun k=>decaying_tolerance_floor ep.le ηp.le (tv k)) ma tail
  have sign:=H.trans (bare_price_le_signPrice mp d _)
  change P.real A*c≤BlockFourier.Temperature.signPrice mp d at sign
  rw [mul_comm] at sign
  exact sign

#print axioms select_fixed_floor_window
#print axioms split_sampler_floor
end KiwiLean.R007.Gaussian
