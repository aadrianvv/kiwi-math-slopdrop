import KiwiLean.R007.OrdinaryCutTerminalTight
import KiwiLean.R007.OrdinaryPermanentGrid
import KiwiLean.R007.OrdinaryGibbsSlice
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

theorem permanent_slope_slice {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r≤1)(br:packetGain<r)(b:ℝ)(p:ℕ)(hp:48≤p)(bp:0<b)(b1:b<1)
    (bs:b^2=(2:ℝ)^(-(1:ℝ)))(bpw:2*b^(2*p)<1):
    ∃ B C:ℝ,0<B ∧ 0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M),
    let V:=permanentUniforms m
    let Ω':=PermanentSample Ω m
    let T:=log ((m:ℝ)+1)
    let F:Ω'→ArrayPair m:=fun z=>(permanentGibbsPair J hm mp lim z).swap
    ∀{ι κ:Type}[Countable ι][Countable κ](t h:ι→ℝ)(_T₁:1≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
       (q:κ→ℝ)(_qmem:∀j,q j∈Icc 0 T){R:ℝ}(_R₀:0≤R){w:ℝ},0<w→
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod V
    let goal: Set Ω' := {z | ∀j,J (interior T (q j)) z.1.1.1≤(B*w+R)*exp (log r*endDepth T (q j))}
    Q.real ((F ⁻¹' relaxedGibbsCuts M m R) \ goal)≤P.real A*C/w^p:=by
  obtain ⟨Cg,g0,G⟩:=permanent_physical_grid J law (g:=1/sqrt 2) le_rfl ar r1 br p hp
  obtain ⟨Cs,s0,S⟩:=logarithmic_queried_seam_bill law b p bp b1 bs bpw (by omega)
  let a:=3*physicalBillAmplitude r 1
  let η:=-log r
  let o:=2*exp (η*log 2)+1
  have rp:0<r:=(by positivity:0<(1:ℝ)/sqrt 2).trans ar
  have den:0<1-(1/sqrt 2)/r:=sub_pos.mpr ((div_lt_one rp).mpr ar)
  have ap:0<a:=by dsimp only [a,physicalBillAmplitude];positivity
  have op:0<o:=by dsimp only [o];positivity
  have ea:=physical_rate_small ar.le r1
  refine ⟨o*a,Cg+Cs/a^p,mul_pos op ap,add_nonneg g0 (div_nonneg s0 (pow_nonneg ap.le _)),?_⟩
  intro m hm M mp lim V Ω' T F ι κ _ _ t h time tm lev q qm R R₀ w wp A Q goal
  let proj:Ω'→Ω:=fun z=>z.1.1.1
  let X:=fun (y:ℝ)(z:Ω)=>J (interior T (log y)) z
  let X':=fun (y:ℝ)(z:Ω')=>X y (proj z)
  let qq:=fun j:κ=>exp (q j)
  let E:=queriedInterpolationBad m η (a*w) X (range qq)
  have pr:MeasurePreserving proj Q (P.restrict A):=measurePreserving_fst.comp (measurePreserving_fst.comp measurePreserving_fst)
  have em:MeasurableSet E:=measurable_queried_interpolation m η (a*w) X (fun _=>eval_meas J _) qq
  have lifted:Q.real (queriedInterpolationBad m η (a*w) X' (range qq))=(P.restrict A).real E:=
    global_packet_event pr E em
  have i:=G hm mp lim t h time tm lev wp
  rw [show physicalBillAmplitude r (3*w)=a*w by rw [physical_bill_linear];unfold a;ring] at i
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
      (fun y (z:Ω')=>J (interior T (log y)) z.1.1.1) (exp '' range q)=_
    rw [queried_wall_is_log_wall m η (o*(a*w)+R) (fun t (z:Ω')=>J (interior T t) z.1.1.1) (range q)]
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

#print axioms permanent_slope_slice

theorem permanent_queried_slice {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    (J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ar:1/sqrt 2<r)(r1:r≤1)(br:packetGain<r)(b:ℝ)(p:ℕ)(hp:48≤p)(bp:0<b)(b1:b<1)
    (bs:b^2=(2:ℝ)^(-(1:ℝ)))(bpw:2*b^(2*p)<1):
    ∃ B C:ℝ,0<B ∧ 0≤C ∧ ∀{m:ℕ}(hm:0<m){M:ℝ}(mp:0<M)(lim:(m:ℝ)≤M),
    let V:=permanentUniforms m
    let Ω':=PermanentSample Ω m
    let T:=log ((m:ℝ)+1)
    let F:Ω'→ArrayPair m:=fun z=>(permanentGibbsPair J hm mp lim z).swap
    ∀{ι κ:Type}[Countable ι][Countable κ](t h:ι→ℝ)(_T₁:1≤T)(_times:∀i,t i∈Set.Icc 0 T)(_levels:∀i,0≤h i)
       (q:κ→ℝ)(_qmem:∀j,q j∈Icc 0 T){w:ℝ},0<w→
    let A:={z:Ω|∀i,J (interior T (t i)) z≤h i}
    let Q:=(((P.restrict A).prod P).prod P).prod V
    let goal: Set Ω' := {z | ∀j,J (interior T (q j)) z.1.1.1≤B*w*exp (log r*endDepth T (q j))}
    Q.real ((F ⁻¹' event m) \ goal)≤P.real A*C/w^p:=by
  obtain ⟨B,C,bp',cp,H⟩ := permanent_slope_slice J law ar r1 br b p hp bp b1 bs bpw
  refine ⟨B,C,bp',cp,?_⟩
  intro m hm M mp lim V Ω' T F ι κ _ _ t h time tm lev q qm w wp
  simpa only [relaxed_zero_eq mp,add_zero] using
    H hm mp lim t h time tm lev q qm (le_refl 0) wp

#print axioms permanent_queried_slice
end KiwiLean.R007.Gaussian
