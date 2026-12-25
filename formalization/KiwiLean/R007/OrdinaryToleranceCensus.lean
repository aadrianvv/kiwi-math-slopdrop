import KiwiLean.R007.OrdinaryRelaxedGibbsSlice
import KiwiLean.R007.OrdinaryGibbsOuter
/-! An arbitrary favorable terminal slope is paid POLYNOMIALLY
on the genuine hard-survival scale; the degree and constant are
uniform over all Durfee sides, all admissible temperatures and all R.
Both low comparison slopes may therefore be summed against charged
Gaussian/exponential terminal tails without a spurious log loss. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open KiwiLean.P4a (grid grid_mem)
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem dyadic_tolerance_growth {R α:ℝ}{N:ℕ}(R0:0≤R)(leN:α≤N)(j:ℕ):
    (1+((2:ℝ)^j+R))^α≤(1+R)^N*((2:ℝ)^N*((2:ℝ)^N)^j):=by
  have p:0≤(2:ℝ)^j:=by positivity
  calc _≤(1+((2:ℝ)^j+R))^(N:ℝ):=rpow_le_rpow_of_exponent_le (by linarith only [p,R0]) leN
       _=(1+((2:ℝ)^j+R))^N:=rpow_natCast _ _
       _≤((1+R)*(1+(2:ℝ)^j))^N:=pow_le_pow_left₀ (by positivity)
           (by nlinarith only [mul_nonneg R0 p]) N
       _≤_:=by rw [mul_pow];apply mul_le_mul_of_nonneg_left _ (by positivity);simpa only [rpow_natCast] using dyadic_height_growth (α:=(N:ℝ)) le_rfl j

theorem actual_negative_tolerance_upper {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r<1)(br:packetGain<r):
    ∃ N p:ℕ,∃ K q Cg:ℝ,48≤p ∧ 0≤K ∧ 0≤q ∧ q<1 ∧ 0≤Cg ∧ ∀{m:ℕ}(_hm:0<m){M:ℝ}(mp:0<M)(_hM:(m:ℝ)≤M){R:ℝ}(_R0:0≤R),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let Ω':=(Ω×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let T:=log ((m:ℝ)+1)
    let g:=grid T
    let Z:=P.real {z|∀i:ℚ,J (interior T (g i)) z≤0}
    let A:=fun j:ℕ=>{z:Ω'|∀i:ℚ,J (interior T (g i)) z.1.1≤((2:ℝ)^j+R)*exp (log r*endDepth T (g i))}
    1≤T→ ∃F:Ω'→ArrayPair m,MeasurePreserving F ((P.prod P).prod V) (pairLaw (expTilt M mp) m) ∧
       terminalHeldGrid P V m M r Cg p F (fun t z=>J (interior T t) z) ∧
       (pairLaw (expTilt M mp) m).real (relaxedGibbsCuts M m R)≤(Z*(1+R)^N)*K ∧ ∀j:ℕ, ((P.prod P).prod V).real ((F ⁻¹' relaxedGibbsCuts M m R) \ A j)≤(Z*(1+R)^N)*K*q^j:=by
  have rp:0<r:=(by positivity:0<(1:ℝ)/sqrt 2).trans ar
  let η:=-log r
  have ep:0<η:=neg_pos.mpr (log_neg rp r1)
  obtain ⟨B,α,bp,_,wall⟩:=finite_soft_polynomial law ep
  let N:=⌈α⌉₊
  let p:=max 48 (N+1)
  have hp:48≤p:=le_max_left _ _
  have Np:N<p:=Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_right _ _)
  let v:=(2:ℝ)^N
  let d:=(2:ℝ)^p
  have vp:0<v:=by dsimp only [v];positivity
  have dp:0<d:=by dsimp only [d];positivity
  have vd:v<d:=pow_lt_pow_right₀ (by norm_num) Np
  let b:ℝ:=1/sqrt 2
  have bpos:0<b:=by dsimp only [b];positivity
  have bsmall:b<1:=by
    apply (div_lt_one (sqrt_pos.mpr (by norm_num))).mpr
    exact Real.one_lt_sqrt_two
  have bs:b^2=(2:ℝ)⁻¹:=by dsimp only [b];rw [div_pow,sq_sqrt (by norm_num),one_pow,one_div]
  have bs':b^2=(2:ℝ)^(-(1:ℝ)):=by simpa only [Real.rpow_neg_one] using bs
  obtain ⟨E,C,Cg,epos,c0,Cg0,slice⟩:=relaxed_queried_slice J law ar r1.le br b p hp bpos bsmall bs'
      (dyadic_excursion_moment bs (by omega))
  obtain ⟨_,_,U₀,_,_,_,cont,rep,_⟩:=finite_reference_continuous_prefactor law
  let q:=v/d
  let V₀:=B*v
  let G:=C*E^p
  let L:=V₀*v*G/(1-q)
  have qp:0≤q:=div_nonneg vp.le dp.le
  have q1:q<1:=(div_lt_one dp).mpr vd
  have Vp:0≤V₀:=mul_nonneg bp.le vp.le
  have Gp:0≤G:=mul_nonneg c0 (pow_nonneg epos.le _)
  have Lp:0≤L:=div_nonneg (mul_nonneg (mul_nonneg Vp vp.le) Gp) (sub_nonneg.mpr q1.le)
  refine ⟨N,p,V₀+L,q,Cg,hp,add_nonneg Vp Lp,qp,q1,Cg0,?_⟩
  intro m hm M mp lim R R0 U V Ω' T g Z A time
  obtain ⟨F,mpF,held,S⟩:=slice hm mp lim
  let μ:Measure Ω':=(P.prod P).prod V
  let proj:Ω'→Ω:=fun z=>z.1.1
  let a:=fun j:ℕ=>{z:Ω|∀i:ℚ,J (interior T (g i)) z≤((2:ℝ)^j+R)*exp (log r*endDepth T (g i))}
  have projLaw:MeasurePreserving proj μ P:=measurePreserving_fst.comp measurePreserving_fst
  have mA(j:ℕ):MeasurableSet (a j):=by
    simp only [a,ofPred_forall];exact MeasurableSet.iInter (fun _=>measurableSet_le (eval_meas J _) measurable_const)
  have πmass(j:ℕ):μ.real (A j)=P.real (a j):=global_packet_event projLaw (a j) (mA j)
  have tm:=grid_mem (zero_le_one.trans time)
  have mono:Monotone A:=by
    intro i j ij z zmem k
    exact (zmem k).trans (mul_le_mul_of_nonneg_right (add_le_add (pow_le_pow_right₀ (by norm_num) ij) (le_rfl (a:=R))) (exp_pos _).le)
  have rawex:=raw_grid_dyadic_exhausts ep.le (U₀ T) (fun t=>fun z=>J (interior T t) z) g tm
      (fun z=>(cont T z).continuousOn) (fun i=>rep T _ (tm i))
  have ex:∀ᵐz ∂μ,z∈F ⁻¹' relaxedGibbsCuts M m R→∃j,z∈A j:=by
    filter_upwards [projLaw.quasiMeasurePreserving.ae rawex] with z hz
    intro _
    change ∃ j:ℕ,∀ i:ℚ,J (interior T (g i)) z.1.1≤(2:ℝ)^j*exp (-η*endDepth T (g i)) at hz
    change ∃ j:ℕ,∀ i:ℚ,J (interior T (g i)) z.1.1≤((2:ℝ)^j+R)*exp (log r*endDepth T (g i))
    obtain ⟨j,hj⟩:=hz
    refine ⟨j,fun i=>?_⟩
    simp only [η,neg_neg] at hj
    exact (hj i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right R0) (exp_pos _).le)
  let ZZ:=Z*(1+R)^N
  have zm:0≤Z:=measureReal_nonneg
  have zz0:0≤ZZ:=mul_nonneg zm (pow_nonneg (by linarith only [R0]) _)
  have cap(j:ℕ):μ.real (A j)≤ZZ*V₀*v^j:=by
    rw [πmass]
    have H:=wall (T:=T) time (D:=((2:ℝ)^j+R)) (by positivity) g (fun _=>0) tm (fun _=>le_rfl)
    simp only [zero_add,η,neg_neg] at H
    exact H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (dyadic_tolerance_growth R0 (N:=N) (Nat.le_ceil _) j) bp.le) zm).trans_eq (by dsimp only [ZZ,V₀,v];ring))
  have err(j:ℕ):(μ.restrict (A (j+1))).real ((F ⁻¹' relaxedGibbsCuts M m R)\A j)≤μ.real (A (j+1))*G/d^j:=by
    let h:=fun i:ℚ=>((2:ℝ)^(j+1)+R)*exp (log r*endDepth T (g i))
    have Bᵣ:=S g h time tm (fun _=>mul_nonneg (by positivity) (exp_pos _).le) g tm R0
        (div_pos (by positivity:0<(2:ℝ)^j) epos)
    have G₀:E*((2:ℝ)^j/E)=(2:ℝ)^j:=mul_div_cancel₀ _ epos.ne'
    change (((P.restrict (a (j+1))).prod P).prod V).real
      ((F ⁻¹' relaxedGibbsCuts M m R)\{z:Ω'|∀i:ℚ,J (interior T (g i)) z.1.1≤
        (E*((2:ℝ)^j/E)+R)*exp (log r*endDepth T (g i))})≤_ at Bᵣ
    rw [G₀,two_aux_wall_restriction] at Bᵣ
    rw [πmass]
    exact Bᵣ.trans_eq (by rw [div_eq_mul_one_div,dyadic_inverse_height epos];dsimp only [G,d];ring)
  have esc(j:ℕ):μ.real ((F ⁻¹' relaxedGibbsCuts M m R)\A j)≤ZZ*L*q^j:=
    (physical_height_escape_ae μ mono ex (fun j=>projLaw.measurable (mA j)) zz0 Vp vp.le Gp dp vd cap err j).trans_eq (by dsimp only [L,q];ring)
  have c₀:μ.real (A 0)≤V₀*ZZ:=by simpa only [pow_zero,mul_one,mul_comm V₀ ZZ] using cap 0
  have e₀:μ.real ((F ⁻¹' relaxedGibbsCuts M m R)\A 0)≤L*ZZ:=by simpa only [pow_zero,mul_one,mul_comm L ZZ] using esc 0
  have H:=physical_height_upper μ c₀ e₀
  have Fp:μ.real (F ⁻¹' relaxedGibbsCuts M m R)=(pairLaw (expTilt M mp) m).real (relaxedGibbsCuts M m R):=global_packet_event mpF _ MeasurableSet.of_discrete
  refine ⟨F,mpF,held,by rw [←Fp];exact H.trans_eq (mul_comm _ _),?_⟩
  intro j
  exact (esc j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left Vp) zz0) (pow_nonneg qp _))

#print axioms actual_negative_tolerance_upper
end KiwiLean.R007.Gaussian
