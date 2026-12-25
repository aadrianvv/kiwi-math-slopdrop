import KiwiLean.R033.PhysicalSplitClock
import KiwiLean.R033.CutHeightPrice
import KiwiLean.R033.PricedPhysicalRows
/-! Width-uniform tightness of a cut in the original two-sign Brownian
window under rare persistence. Both signs are monitored, even though
conditioning destroys independence of the rows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def cutSign {X:Type*}(sg:Bool)(z:X×X):X:=if sg then z.2 else z.1

theorem cutSign_meas {X:Type*}[MeasurableSpace X](sg:Bool):Measurable (@cutSign X sg):=by
  cases sg <;>first|exact measurable_fst|exact measurable_snd

theorem cutSign_pres {X:Type*}[MeasurableSpace X](P:Measure X)[IsProbabilityMeasure P](sg:Bool):
    MeasurePreserving (@cutSign X sg) (P.prod P) P:=by
  cases sg <;>first|exact measurePreserving_fst|exact measurePreserving_snd

theorem cutClock_embedding (i:ℕ):cutClock i=log 2+(i:ℝ)*log 2:=by
  rw [cutClock,actualStart,log_mul (by norm_num) (pow_ne_zero _ (by norm_num)),log_pow]

theorem physical_cut_posterior (F:FBM.{0} (1/2)):
    ∃C:ℝ,0≤C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀h:ℕ,2≤h→∀(S:Set ℝ),S.Nonempty→(∀x∈S,2≤exp x∧exp x≤(h:ℝ)+2)→
    ∀k l:ℝ→ℝ,Continuous k→Continuous l→(∀x∈S,0≤k x)→(∀x∈S,0≤l x)→
    ∀(sg:Bool)(K:ℕ),let A:=physicalSignedEvent F h S k l
    let H:=fun z:DyadicWorld F=>physicalCutHeight F h (fun i=>cutSign sg (z i).1) (cutClock K)
    Integrable H W ∧ (∫z in A,H z ∂W)/W.real A≤C:=by
  obtain ⟨B,bp,price⟩:=observed_marked_moment F
  let v:=∫w,‖F.block 1 w‖^2 ∂F.μ
  let D:=sqrt (v*B)
  let r:=exp (-(log 2)/2)
  have rp:r<1:=exp_lt_one_iff.mpr (by have q:=log_pos (show (1:ℝ)<2 by norm_num);linarith only [q])
  have dp:0≤D:=sqrt_nonneg _
  refine ⟨sqrt 2*D*(2*(1-r)⁻¹),mul_nonneg (mul_nonneg (sqrt_nonneg _) dp) (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr rp.le))),?_⟩
  intro W _ blk noise h wh S ne ran k l ck cl hk hl sg K
  let e:=fun (i:ℕ)(z:DyadicWorld F)=>(z i).1
  let g:=fun (i:ℕ)(z:DyadicWorld F)=>blockHeight F (actualStart i) (cutSign sg (e i z))
  let A:=physicalSignedEvent F h S k l
  have P(i:ℕ):MeasurePreserving (fun z=>cutSign sg (e i z)) W F.μ:=(cutSign_pres F.μ sg).comp (noise i)
  have mg(i:ℕ):Measurable (g i):=(blockHeight_meas F _).comp (P i).measurable
  have I(i:ℕ):MemLp (g i) 2 W:=(memLp_two_iff_integrable_sq (mg i).aestronglyMeasurable).2
    ((P i).hasLaw.integrable_comp (blockHeight_moment F (actualStart_pos i) 2).1)
  have E(i:ℕ):(∫z,g i z^2 ∂W)=v:=((P i).hasLaw.integral_comp ((blockHeight_meas F _).pow_const 2).aestronglyMeasurable).trans
    (blockHeight_moment F (actualStart_pos i) 2).2
  have ind:iIndepFun (fun (i:ℕ)(z:DyadicWorld F)=>(e i z,g i z)) W:=
    blk.comp (fun (i:ℕ)(z:SignBlock F (2^i))=>(z.1,blockHeight F (actualStart i) (cutSign sg z.1)))
      (fun i=>measurable_fst.prodMk ((blockHeight_meas F _).comp ((cutSign_meas sg).comp measurable_fst)))
  have Pj(i:ℕ)(hi:i<prefixCover h):(∫z in A,g i z ∂W)/W.real A≤D:=by
    have q:=price W e g noise mg ind h wh ⟨i,hi⟩ S ne ran k l ck cl hk hl (fun z=>blockHeight_nonneg _ _ _) (I i)
    change ((∫z in A,g i z ∂W)/W.real A)^2≤(∫z,g i z^2 ∂W)*B at q
    rw [E] at q
    exact Real.le_sqrt_of_sq_le q
  let G:=fun (i:ℕ)(z:DyadicWorld F)=>sqrt 2*g i z
  have J(i:ℕ):Integrable (G i) W:=((I i).integrable (by norm_num)).const_mul _
  have Bnd(i:ℕ)(hi:i<prefixCover h):(∫z in A,G i z ∂W)/W.real A≤sqrt 2*D:=by
    have b:=mul_le_mul_of_nonneg_left (Pj i hi) (sqrt_nonneg 2)
    simpa only [G,integral_const_mul,mul_div_assoc] using b
  constructor
  · change Integrable (fun z=>∑ i∈range (prefixCover h),G i z*exp (-|cutClock i-cutClock K|/2)) W
    exact integrable_finsetSum _ (fun i _=>(J i).mul_const _)
  · have R:=dyad_cut_height_price W A G (sqrt 2*D) (mul_nonneg (sqrt_nonneg _) dp) (prefixCover h) K (fun i _=>J i) Bnd
    simpa only [physicalCutHeight,cutHeight,cutClock_embedding,G,g,e,r] using R
#print axioms physical_cut_posterior
end KiwiLean.R033
