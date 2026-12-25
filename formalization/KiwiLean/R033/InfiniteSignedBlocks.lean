import KiwiLean.R033.PhysicalStreamDefs
import KiwiLean.R033.AllSignedBlocks
import Mathlib.Probability.Independence.InfinitePi
/-! A single joint coupling law, independent of the endpoint cutoff. Both the
signed Brownian pair and the original iid coefficients are recoverable on
every block. The all-positions pathwise estimate holds simultaneously on all
dyadic blocks (so finite truncations use the very same coupling). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem independent_physical_blocks (F:FBM (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
       iIndepFun (fun (i:ℕ)(ω:DyadicWorld F)=>ω i) W ∧
       (∀i:ℕ,MeasurePreserving (fun ω:DyadicWorld F=>(ω i).1) W (F.μ.prod F.μ)) ∧
       (∀i:ℕ,MeasurePreserving (dyadRawProjection F i) W (Measure.pi (fun _:Fin ((2^i)*2)=>ν))) ∧
       (∀i:ℕ,Integrable (fun ω:DyadicWorld F=>physicalMark F (2^i) (ω i)^2) W ∧
          (∫ω,physicalMark F (2^i) (ω i)^2 ∂W)≤C/((i:ℝ)+1)^γ) ∧
       ∀ᵐ ω ∂W,∀i:ℕ,fullPrimitiveMatch F (2^i) (ω i):=by
  obtain ⟨C,c0,A⟩:=all_physical_dyadic_primitives F ν H H0 H2 hg mom
  choose Q meas wQ aQ I B good using A
  let _ :∀i,IsProbabilityMeasure (Q i):=meas
  let W:=Measure.infinitePi Q
  have E(i:ℕ):MeasurePreserving (fun ω:DyadicWorld F=>ω i) W (Q i):=measurePreserving_eval_infinitePi Q i
  refine ⟨C,c0,W,inferInstance,iIndepFun_infinitePi (X:=fun _ w=>w) (fun _=>measurable_id),?_,?_,?_,?_⟩
  · intro i;exact (wQ i).comp (E i)
  · intro i;exact (aQ i).comp (E i)
  · intro i
    have M:Measurable (fun z=>physicalMark F (2^i) z^2):=(physicalMark_meas F _).pow_const _
    exact ⟨(E i).hasLaw.integrable_comp (I i),((E i).hasLaw.integral_comp M.aestronglyMeasurable).trans_le (B i)⟩
  · exact ae_all_iff.mpr (fun i=>(E i).quasiMeasurePreserving.ae (good i))
#print axioms independent_physical_blocks
end KiwiLean.R033
