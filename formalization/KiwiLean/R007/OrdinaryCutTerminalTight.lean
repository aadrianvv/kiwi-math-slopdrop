import KiwiLean.R007.OrdinaryActualTerminalMark
import KiwiLean.R007.OrdinaryTerminalPriceSelection
/-! Genuine ordinary area contrast is tight ON the rare-cut scale.
One fixed contrast box works for every horizon and physical
temperature, not just for a single already-conditioned sequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open KiwiLean.P4a (grid grid_mem)
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem relaxed_zero_eq {m:ℕ}{M:ℝ}(mp:0<M):relaxedGibbsCuts M m 0=event m:=by
  calc _=originalIntegerSigns m (actualUnscaledSign M (id:ArrayPair m→ArrayPair m)):=by
         ext v;simp only [relaxedGibbsCuts,originalIntegerSigns,actualUnscaledSign,mem_ofPred_eq,
           zero_mul,zero_div,id_eq]
       _=event m:=true_original_integer_signs M mp id

theorem original_cut_contrast_tight {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r<1)(br:packetGain<r)(eh:-log r≤1/4){ε:ℝ}(eps:0<ε):
    ∃X:ℝ,0<X ∧ ∀{m:ℕ},0<m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
    let T:=log ((m:ℝ)+1)
    let Z:=P.real {z|∀i:ℚ,J (interior T (grid T i)) z≤0}
    1≤T→(pairLaw (expTilt M mp) m).real ((event m)∩{v|X<lastWingContrast m M v})≤ε*Z:=by
  have rp:0<r:=(by positivity:0<(1:ℝ)/sqrt 2).trans ar
  have ep:0< -log r:=neg_pos.mpr (log_neg rp r1)
  obtain ⟨N,p,K,q,Cg,hp,k0,q0,q1,g0,S⟩:=actual_negative_tolerance_upper J law ar r1 br
  obtain ⟨Bg,α,bg,_,G⟩:=genuine_retained_terminal_contrast law ep eh
  obtain ⟨Bs,β,bs,_,soft⟩:=finite_soft_polynomial law ep
  obtain ⟨j,hj⟩:=choose_terminal_height (K:=K) q0 q1 eps
  let D:ℝ:=(2:ℝ)^j
  have dp:0<D:=by dsimp only [D];positivity
  let a:=Bs*(1+D)^β*Cg
  let b:=Bg*(1+(D+2))^α
  have a0:0≤a:=by dsimp only [a];positivity
  have b0:0≤b:=by dsimp only [b];positivity
  obtain ⟨w,x,wp,aw,bx⟩:=choose_terminal_thresholds a0 b0 eps (by omega:1≤p)
  let X:=max 1 (x+physicalBillAmplitude r w)
  have xh:x+physicalBillAmplitude r w≤X:=le_max_right _ _
  refine ⟨X,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro m hm M mp lim T Z time
  obtain ⟨F,mpF,held,_,esc⟩:=S hm mp lim (R:=0) le_rfl time
  let U:Measure unitInterval:=volume
  let V:=Measure.pi fun _:PacketIndex m=>U.prod U
  let μ:=(P.prod P).prod V
  let A:={z:Ω|∀i:ℚ,J (interior T (grid T i)) z≤D*exp (log r*endDepth T (grid T i))}
  let A':=(fun z:(Ω×Ω)×(PacketIndex m→unitInterval×unitInterval)=>z.1.1) ⁻¹' A
  let H:=F ⁻¹' event m
  let B:=F ⁻¹' {v:ArrayPair m | X<lastWingContrast m M v}
  have meB:MeasurableSet B:=mpF.measurable MeasurableSet.of_discrete
  have e:μ.real (H\A')≤Z*K*q^j:=by
    simpa only [relaxed_zero_eq mp,add_zero,one_pow,mul_one] using esc j
  have wall:=soft (D:=D) time dp.le (grid T) (fun _=>0)
    (grid_mem (zero_le_one.trans time)) (fun _=>le_rfl)
  simp only [zero_add,neg_neg] at wall
  have mass:P.real A≤Bs*(1+D)^β*Z:=wall
  have low:((μ.restrict A').real B)≤(a/w^p+exp (1/2-x)*b)*Z:=by
    have gh:=G V F held time dp.le wp x
    have smaller:B⊆{z|x+physicalBillAmplitude r w<lastWingContrast m M (F z)}:=
      fun z hz=>xh.trans_lt hz
    rw [two_aux_wall_restriction] at gh
    have out:((μ.restrict A').real B)≤P.real A*Cg/w^p+
      exp (1/2-x)*(b*Z):=(measureReal_mono smaller (measure_ne_top (μ.restrict A') _)).trans gh
    have s:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right mass g0) (pow_nonneg wp.le p)
    exact out.trans ((add_le_add s le_rfl).trans_eq (by dsimp only [a];ring))
  have cov:H∩B⊆(H\A')∪(B∩A'):=by
    rintro z ⟨h₁,h₂⟩;by_cases h₃:z∈A'
    · exact Or.inr ⟨h₂,h₃⟩
    · exact Or.inl ⟨h₁,h₃⟩
  have sum:μ.real (H∩B)≤μ.real (H\A')+(μ.restrict A').real B:=by
    rw [measureReal_restrict_apply meB]
    exact (measureReal_mono cov (measure_ne_top _ _)).trans (measureReal_union_le ..)
  have eq:μ.real (H∩B)=(pairLaw (expTilt M mp) m).real ((event m)∩{v|X<lastWingContrast m M v}):=
    global_packet_event mpF _ MeasurableSet.of_discrete
  rw [←eq];apply sum.trans;apply (add_le_add e low).trans
  have s:K*q^j+(a/w^p+exp (1/2-x)*b)≤ε:=by linarith only [hj.le,aw,bx]
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right s (show 0≤Z from measureReal_nonneg))

#print axioms original_cut_contrast_tight
end KiwiLean.R007.Gaussian
