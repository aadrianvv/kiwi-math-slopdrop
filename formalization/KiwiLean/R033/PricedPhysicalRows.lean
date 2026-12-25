import KiwiLean.R033.ObservedMarkedMoment
import KiwiLean.R033.PhysicalStreamDefs
import KiwiLean.R033.PhysicalMarkDefs
/-! The two signed real white-noise survivals price the genuine paired row. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def physicalSignedEvent (F:FBM (1/2))(H:ℕ)(S:Set ℝ)(k h:ℝ→ℝ):Set (DyadicWorld F):=
  observedPairEvent F H (fun i (z:DyadicWorld F)=>(z i).1) S k h
theorem priced_physical_rows (F:FBM.{0} (1/2))(W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (noise:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))
    {B γ:ℝ}(b0:0<B)(J:∀i:ℕ,Integrable (fun w:DyadicWorld F=>physicalMark F (2^i) (w i)^2) W ∧
          (∫w,physicalMark F (2^i) (w i)^2 ∂W)≤B/((i:ℝ)+1)^γ):
    ∃C:ℝ,0<C ∧
       (∀i,Integrable (fun z:DyadicWorld F=>physicalMark F (2^i) (z i)) W) ∧
       ∀h:ℕ,2≤h→∀j:Fin (prefixCover h),∀S:Set ℝ,S.Nonempty→
       (∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)→
       ∀k l:ℝ→ℝ,Continuous k→Continuous l→(∀x∈S,0≤k x)→(∀x∈S,0≤l x)→
       let A:=physicalSignedEvent F h S k l
       ((∫z in A,physicalMark F (2^j.val) (z j.val) ∂W)/W.real A)^2≤C/((j.val:ℝ)+1)^γ:=by
  let f:=fun (i:ℕ)(y:DyadicWorld F)=>physicalMark F (2^i) (y i)
  let e:=fun (i:ℕ)(y:DyadicWorld F)=>(y i).1
  have mf(i:ℕ):Measurable (f i):=(physicalMark_meas F (2^i)).comp (measurable_pi_apply i)
  have f₂(i:ℕ):MemLp (f i) 2 W:=(memLp_two_iff_integrable_sq (mf i).aestronglyMeasurable).2 (J i).1
  have ind:iIndepFun (fun (i:ℕ)(z:DyadicWorld F)=>(e i z,f i z)) W:=
    blk.comp (fun (i:ℕ)(v:SignBlock F (2^i))=>(v.1,physicalMark F (2^i) v))
      (fun i=>measurable_fst.prodMk (physicalMark_meas F (2^i)))
  obtain ⟨D,d0,price⟩:=observed_marked_moment F
  refine ⟨B*D,mul_pos b0 d0,fun i=>(f₂ i).integrable (by norm_num),?_⟩
  intro h wh j S ne range k l ck cl hk hl
  have P:=price W e f noise mf ind h wh j S ne range k l ck cl hk hl
    (fun z=>sqrt_nonneg _) (f₂ _)
  have G:=mul_le_mul_of_nonneg_right (J j.val).2 d0.le
  exact P.trans (G.trans_eq (by ring))
#print axioms priced_physical_rows
end KiwiLean.R033
