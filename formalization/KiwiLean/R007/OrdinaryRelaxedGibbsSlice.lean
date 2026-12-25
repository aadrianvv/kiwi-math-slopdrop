import KiwiLean.P4a.WindowGrid
import KiwiLean.R007.OrdinaryLinearAllowance
import KiwiLean.R007.OrdinaryGibbsSlice
/-! Genuine finite array upper conditional escape with arbitrary signed
entrance slope. A fixed tolerance R only increases the required
soft-wall allowance by R, not by a constant paid on every block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open KiwiLean.P4a (grid grid_mem)
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def relaxedGibbsCuts (M:ℝ)(m:ℕ)(R:ℝ):Set (ArrayPair m) :=
   {v|∀k:ℕ,1≤k→k≤m→-rdgap k v/(2*M)≤R*(k:ℝ)/sqrt ((m:ℝ)+1)}

def terminalHeldGrid {Ω Y:Type}[MeasurableSpace Ω][MeasurableSpace Y]
    (P:Measure Ω)(V:Measure Y)(m:ℕ)(M r C:ℝ)(p:ℕ)
    (F:(Ω×Ω)×Y→ArrayPair m)(W:ℝ→Ω→ℝ):Prop:=
    let T:=log ((m:ℝ)+1)
    ∀D:ℝ,0≤D→1≤T→∀w:ℝ,0<w→
    let A:={z|∀i:ℚ,W (grid T i) z≤D*exp (log r*endDepth T (grid T i))}
    let Q:=((P.restrict A).prod P).prod V
    Q.real (integerCouplingBad m (-log r) (physicalBillAmplitude r w) (actualUnscaledSign M F)
      (fun y z=>W (log y) z.1.1))≤P.real A*C/w^p

theorem relaxed_queried_slice {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r≤1)(br:packetGain<r)(b:ℝ)(p:ℕ)(hp:48≤p)(bp:0<b)(b1:b<1)
    (bs:b^2=(2:ℝ)^(-(1:ℝ)))(bpw:2*b^(2*p)<1):
    ∃ B C G:ℝ,0<B ∧ 0≤C ∧ 0≤G ∧ ∀{m:ℕ}(_hm:0<m){M:ℝ}(mp:0<M)(_hM:(m:ℝ)≤M),
    let U:Measure unitInterval:=volume
    let V:=Measure.pi fun _:PacketIndex m=>U.prod U
    let Ω':=(Ω×Ω)×(PacketIndex m→unitInterval×unitInterval)
    let T:=log ((m:ℝ)+1)
    ∃F:Ω'→ArrayPair m,MeasurePreserving F ((P.prod P).prod V) (pairLaw (expTilt M mp) m) ∧
    terminalHeldGrid P V m M r G p F (fun t z=>J (interior T t) z) ∧
    ∀{ι κ:Type}[Countable ι][Countable κ](t h:ι→ℝ)(_T₁:1≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
       (q:κ→ℝ)(_qmem:∀j,q j∈Icc 0 T){R:ℝ}(_R₀:0≤R){w:ℝ},0<w→
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=((P.restrict A).prod P).prod V
    let goal: Set Ω' := {z | ∀j,J (interior T (q j)) z.1.1≤(B*w+R)*exp (log r*endDepth T (q j))}
    Q.real ((F ⁻¹' relaxedGibbsCuts M m R) \ goal)≤P.real A*C/w^p:=by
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
  refine ⟨o*a,Cg+Cs/a^p,Cg,mul_pos op ap,add_nonneg g0 (div_nonneg s0 (pow_nonneg ap.le _)),g0,?_⟩
  intro m hm M mp lim U V Ω' T
  obtain ⟨F,mpF,bill⟩:=G hm mp lim
  refine ⟨F,mpF,?_,?_⟩
  · intro D d0 time w wp
    exact bill (grid T) (fun i=>D*exp (log r*endDepth T (grid T i))) time
      (grid_mem (zero_le_one.trans time)) (fun _=>mul_nonneg d0 (exp_pos _).le) wp
  intro ι κ _ _ t h time tm lev q qm R R₀ w wp A Q goal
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
  have contain:(F ⁻¹' relaxedGibbsCuts M m R) \ queriedSoftWall m η (o*(a*w)+R) X' (range qq) ⊆
       integerCouplingBad m η (a*w) (actualUnscaledSign M F) X' ∪ queriedInterpolationBad m η (a*w) X' (range qq):=by
    refine Set.Subset.trans ?_ (relaxed_queried_control hm ea.1 ea.2 (mul_pos ap wp).le R₀ _ X' (Set.range qq))
    rintro z ⟨sg,ng⟩
    refine ⟨?_,ng⟩
    intro l lp lm
    by_cases small:l≤m
    · exact sg l lp small
    · have eq:l=m+1:=by omega
      rw [eq]
      have h₀:=sg m hm le_rfl
      unfold actualUnscaledSign
      rw [last_true_gap]
      change -rdgap m (F z)/(2*M)≤_ at h₀
      apply h₀.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ m)) R₀)
        (sqrt_nonneg _)
  have H:Q.real ((F ⁻¹' relaxedGibbsCuts M m R) \ queriedSoftWall m η (o*(a*w)+R) X' (Set.range qq))≤_ :=
    ((measureReal_mono contain (measure_ne_top _ _)).trans (measureReal_union_le ..)).trans (add_le_add i j)
  have qeq:range qq=exp '' range q:=by
    ext y;constructor
    · rintro ⟨j,rfl⟩;exact ⟨q j,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩;exact ⟨j,rfl⟩
  have geq:queriedSoftWall m η (o*(a*w)+R) X' (range qq)=goal:=by
    rw [qeq]
    change queriedSoftWall m η (o*(a*w)+R)
      (fun y (z:Ω')=>J (interior T (log y)) z.1.1) (exp '' range q)=_
    rw [queried_wall_is_log_wall m η (o*(a*w)+R) (fun t (z:Ω')=>J (interior T t) z.1.1) (range q)]
    ext z;constructor
    · intro hz j
      simpa only [η,neg_neg,mul_assoc] using hz (q j) (qm j) ⟨j,rfl⟩
    · rintro hz _ _ ⟨j,rfl⟩
      simpa only [η,neg_neg,mul_assoc] using hz j
  change Q.real ((F ⁻¹' relaxedGibbsCuts M m R) \ queriedSoftWall m η (o*(a*w)+R) X' (range qq))≤_ at H
  rw [geq] at H
  exact H.trans_eq (by
    rw [mul_pow]
    first | (field_simp [ap.ne',wp.ne']; done) | (field_simp [ap.ne',wp.ne']; ring))

#print axioms relaxed_queried_slice
end KiwiLean.R007.Gaussian
