import KiwiLean.R033.InfiniteSignedBlocks
import KiwiLean.R033.ThreeOrderingLaw
/-! Genuine ordinary Kac polynomial on the same space as the marked
persistence windows. The coefficient stream and the finite
forward/middle/reversed assembly retain exactly their original laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem raw_physical_Kac_family (F:FBM (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
       iIndepFun (fun (i:ℕ)(ω:DyadicWorld F)=>ω i) W ∧
       MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)) ∧
       (∀n H:ℕ,MeasurePreserving (wholeEndRead (ordinaryPhysicalStream F) n H)
          (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν))) ∧
       (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ)) ∧
       (∀i:ℕ,Integrable (fun w:DyadicWorld F=>physicalMark F (2^i) (w i)^2) W ∧
          (∫w,physicalMark F (2^i) (w i)^2 ∂W)≤C/((i:ℝ)+1)^γ) ∧
       ∀ᵐ w ∂W,∀i:ℕ,fullPrimitiveMatch F (2^i) (w i):=by
  obtain ⟨C,c0,W,wp,blocks,noise,marg,moment,match0⟩:=independent_physical_blocks F ν H H0 H2 hg mom
  let _ :IsProbabilityMeasure W:=wp
  let X:=fun (i:ℕ)(v:SignBlock F (2^i))=>interleavePair _ (v.2.1.1,v.2.2.1)
  have mx(i:ℕ):Measurable (X i):=by
    apply ((interleave_iid_law _ ν).measurable).comp
    exact (measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
       (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)):=
    genuine_iid_from_dyadic_blocks W ν (dyadRawProjection F) marg (blocks.comp X mx)
  exact ⟨C,c0,W,wp,blocks,raw,whole_end_iid W ν (ordinaryPhysicalStream F) raw,noise,moment,match0⟩
#print axioms raw_physical_Kac_family
end KiwiLean.R033