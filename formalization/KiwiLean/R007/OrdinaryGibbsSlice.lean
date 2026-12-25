import KiwiLean.R007.OriginalGridProbability
import KiwiLean.R007.LogarithmicSeamPrice
import KiwiLean.R007.PhysicalHeightRemoval
/-! Genuine original-array loss on every retained height. The sampler is
selected once before both the retaining wall and the target wall. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

theorem physical_bill_linear (r w:ℝ):physicalBillAmplitude r w=physicalBillAmplitude r 1*w:=by
  simp only [physicalBillAmplitude,mul_one];ring

theorem original_queried_slice {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r≤1)(br:packetGain<r)(b:ℝ)(p:ℕ)(hp:48≤p)(bp:0<b)(b1:b<1)
    (bs:b^2=(2:ℝ)^(-(1:ℝ)))(bpw:2*b^(2*p)<1):
    ∃ B C:ℝ,0<B ∧ 0≤C ∧ ∀{m:ℕ}(_hm:0<m){M:ℝ}(mp:0<M)(_hM:(m:ℝ)≤M),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let Ω':=(Ω×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let T:=log ((m:ℝ)+1)
    ∃F:Ω'→ArrayPair m,MeasurePreserving F ((P.prod P).prod V) (pairLaw (expTilt M mp) m) ∧
    ∀{ι κ:Type}[Countable ι][Countable κ](t h:ι→ℝ)(_T₁:1≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
       (q:κ→ℝ)(_qmem:∀j,q j∈Icc 0 T){w:ℝ},0<w→
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=((P.restrict A).prod P).prod V
    let goal: Set Ω' := {z | ∀j,J (interior T (q j)) z.1.1≤B*w*exp (log r*endDepth T (q j))}
    Q.real ((F ⁻¹' event m) \ goal)≤P.real A*C/w^p:=by
  obtain ⟨Cg,g0,G⟩:=actual_gibbs_grid_probability J law (g:=1/sqrt 2) le_rfl ar r1 br p hp
  obtain ⟨Cs,s0,S⟩:=logarithmic_queried_seam_bill law b p bp b1 bs bpw (by omega)
  let a:=physicalBillAmplitude r 1
  let η:=-log r
  let o:=2*exp (η*log 2)+1
  have rp:0<r:=(by positivity:0<(1:ℝ)/sqrt 2).trans ar
  have den:0<1-(1/sqrt 2)/r:=sub_pos.mpr ((div_lt_one rp).mpr ar)
  have ap:0<a:=by dsimp only [a,physicalBillAmplitude];positivity
  have op:0<o:=by dsimp only [o];positivity
  have ea:=physical_rate_small ar.le r1
  refine ⟨o*a,Cg+Cs/a^p,mul_pos op ap,add_nonneg g0 (div_nonneg s0 (pow_nonneg ap.le _)),?_⟩
  intro m hm M mp lim U V Ω' T
  obtain ⟨F,mpF,bill⟩:=G hm mp lim
  refine ⟨F,mpF,?_⟩
  intro ι κ _ _ t h time tm lev q qm w wp A Q goal
  let proj:Ω'→Ω:=fun z=>z.1.1
  let X:=fun (y:ℝ)(z:Ω)=>J (interior T (log y)) z
  let X':=fun (y:ℝ)(z:Ω')=>X y (proj z)
  let qq:=fun j:κ=>exp (q j)
  let E:=queriedInterpolationBad m η (a*w) X (range qq)
  have pr:MeasurePreserving proj Q (P.restrict A):=measurePreserving_fst.comp measurePreserving_fst
  have em:MeasurableSet E:=measurable_queried_interpolation m η (a*w) X (fun _=>eval_meas J _) qq
  have lifted:Q.real (queriedInterpolationBad m η (a*w) X' (range qq))=(P.restrict A).real E:=
    global_packet_event pr E em
  have i:=bill t h time tm lev wp
  rw [physical_bill_linear] at i
  have j:=lifted.le.trans (S time t h tm lev qq ea.1 ea.2 (mul_pos ap wp))
  have H:=actual_queried_escape_price Q hm mp η (a*w) ea.1 (mul_pos ap wp).le F X' (range qq) i j
  have qeq:range qq=exp '' range q:=by
    ext y;constructor
    · rintro ⟨j,rfl⟩;exact ⟨q j,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩;exact ⟨j,rfl⟩
  have geq:queriedSoftWall m η (o*(a*w)) X' (range qq)=goal:=by
    rw [qeq]
    change queriedSoftWall m η (o*(a*w))
      (fun y (z:Ω')=>J (interior T (log y)) z.1.1) (exp '' range q)=_
    rw [queried_wall_is_log_wall m η (o*(a*w)) (fun t (z:Ω')=>J (interior T t) z.1.1) (range q)]
    ext z;constructor
    · intro hz j
      simpa only [η,neg_neg,mul_assoc] using hz (q j) (qm j) ⟨j,rfl⟩
    · rintro hz _ _ ⟨j,rfl⟩
      simpa only [η,neg_neg,mul_assoc] using hz j
  change Q.real ((F ⁻¹' event m) \ queriedSoftWall m η (o*(a*w)) X' (range qq))≤_ at H
  rw [geq] at H
  exact H.trans_eq (by
    rw [mul_pow]
    first | (field_simp [ap.ne',wp.ne']; done) | (field_simp [ap.ne',wp.ne']; ring))
#print axioms original_queried_slice
end KiwiLean.R007.Gaussian
