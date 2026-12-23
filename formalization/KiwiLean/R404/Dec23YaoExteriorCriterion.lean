import KiwiLean.R404.Dec23YaoCorrelationRadius
import KiwiLean.R404.Dec23YaoPhysicalCircuits
import KiwiLean.R404.Dec23NolinOneScalePhysical
/-! Act on the actual Cartesian yellow circuit bound of Yao (Eq. 8):
neither a signed continuum decay nor a nearcritical four-arm lower,
Kesten length product, or spatial independence of these circles is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Yao
open Set Filter MeasureTheory Real KiwiLean.R398.Arm Pivotal RectPivotal
open scoped ENNReal Classical Topology

theorem exterior_from_yellow_circuits (A:ℝ→Set Config){a C c u:ℝ}(ap:0<a)(Cp:0<C)(cp:0<c)(up:0<u)
    (criticalLower:∀ᶠ R:ℝ in atTop,a≤R^(5/4:ℝ)*(siteLaw critical).real (A R))
    (yao:∀p:Icc (0:ℝ) 1,0<(critical:ℝ)-(p:ℝ)→(critical:ℝ)-(p:ℝ)≤u→
      let L:=correlationLength (fun r=>(siteLaw critical).real (A r)) ((critical:ℝ)-(p:ℝ))
      ∀R:ℝ,L≤R→(siteLaw p).real (yellowCircuit R)ᶜ≤C*exp (-(c*R/L))):
    OffCriticalCrossingDecay:=by
  apply Nolin.outside_decay_from_one_measured_scale
  obtain ⟨B,Bp,H⟩:=correlation_length_upper (fun r=>(siteLaw critical).real (A r)) ap criticalLower
  have decay:Tendsto (fun z:ℝ=>(81*129*C)*exp (-(c*z))) atTop (𝓝 0):=by
    have d:Tendsto (fun z:ℝ=> -(c*z)) atTop atBot:=tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos cp).mpr tendsto_id)
    simpa only [Function.comp_apply,mul_zero] using (tendsto_exp_atBot.comp d).const_mul (81*129*C)
  obtain ⟨s₀,small⟩:=eventually_atTop.mp (decay.eventually (eventually_lt_nhds (exp_pos (-1))))
  let S:=max 1 s₀
  have S1:1≤S:=le_max_left _ _
  have Sp:0<S:=zero_lt_one.trans_le S1
  let K:=64*(S+1)+1
  have Kp:0<K:=by dsimp only [K];positivity
  refine ⟨u,K*B,up,mul_pos Kp Bp,?_⟩
  intro p ne near
  let q:=Nolin.minority p
  let δ:=|(p:ℝ)-(critical:ℝ)|
  have dp:0<δ:=abs_pos.mpr (sub_ne_zero.mpr (fun z=>ne (Subtype.ext z)))
  have d1:δ≤1:=by change |(p:ℝ)-1/2|≤1;exact abs_le.mpr ⟨by linarith only [p.2.1],by linarith only [p.2.2]⟩
  have qe:(critical:ℝ)-(q:ℝ)=δ:=by dsimp only [q];rw [Nolin.minority_formula];change 1/2-(1/2-δ)=δ;ring
  let L:=correlationLength (fun r=>(siteLaw critical).real (A r)) δ
  have L1:1≤L:=(H δ dp d1).1
  have Lp:0<L:=zero_lt_one.trans_le L1
  have upper:L≤B*referenceRadius p:=(H δ dp d1).2
  let r:=⌈S*L⌉₊
  have ceil:S*L≤(r:ℝ):=Nat.le_ceil _
  have cup:(r:ℝ)<S*L+1:=Nat.ceil_lt_add_one (mul_nonneg Sp.le Lp.le)
  have LR:L≤(r:ℝ):=(le_mul_of_one_le_left Lp.le S1).trans ceil
  have rp:0<r:=Nat.cast_pos.mp (Lp.trans_le LR)
  refine ⟨64*r,by positivity,?_,?_⟩
  · have step:(64:ℝ)*r+1≤K*L:=by
      dsimp only [K];linarith only [cup,L1]
    push_cast
    exact (step.trans (mul_le_mul_of_nonneg_left upper Kp.le)).trans_eq (by ring)
  · have raw:=yao q (qe ▸ dp) (qe ▸ near)
    rw [qe] at raw
    have ringP:=(native_easy_price q rp).trans (mul_le_mul_of_nonneg_left (raw (4*(r:ℝ)) (by linarith only [LR,Lp]:L≤4*(r:ℝ))) (by norm_num))
    have times:S≤4*(r:ℝ)/L:=(le_div_iff₀ Lp).mpr (ceil.trans (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) r) (by norm_num)))
    have expb:exp (-(c*(4*(r:ℝ))/L))≤exp (-(c*S)):=exp_le_exp.mpr (by rw [mul_div_assoc];exact neg_le_neg (mul_le_mul_of_nonneg_left times cp.le))
    calc 81*Nolin.easyCross q (64*r)≤81*(129*(C*exp (-(c*(4*(r:ℝ))/L)))):=mul_le_mul_of_nonneg_left ringP (by norm_num)
         _=(81*129*C)*exp (-(c*(4*(r:ℝ))/L)):=by ring
         _≤(81*129*C)*exp (-(c*S)):=mul_le_mul_of_nonneg_left expb (by positivity)
         _≤_ := (small S (le_max_right _ _)).le

#print axioms exterior_from_yellow_circuits
end KiwiLean.R404.Triangular.Yao
end
