import KiwiLean.R033.PricedPhysicalRows
import KiwiLean.R033.OrdinaryPhysicalKac
/-! Genuine rare-event conditional rate for original iid coefficient
approximation marks. The parameter range is uniform over all even or odd
cutoffs and arbitrary continuous nonnegative barriers, and applies to
terminal incomplete blocks. Both Brownian signs are conditioned at once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem original_posterior_rate (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
       MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)) ∧
       (∀n h:ℕ,MeasurePreserving (wholeEndRead (ordinaryPhysicalStream F) n h)
          (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν))) ∧
       (∀ᵐ w ∂W,∀i:ℕ,fullPrimitiveMatch F (2^i) (w i)) ∧
       (∀i,Integrable (fun z:DyadicWorld F=>physicalMark F (2^i) (z i)) W) ∧
       ∀h:ℕ,2≤h→∀j:Fin (prefixCover h),∀S:Set ℝ,S.Nonempty→
       (∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)→
       ∀k l:ℝ→ℝ,Continuous k→Continuous l→(∀x∈S,0≤k x)→(∀x∈S,0≤l x)→
       let A:=physicalSignedEvent F h S k l
       ((∫z in A,physicalMark F (2^j.val) (z j.val) ∂W)/W.real A)^2≤C/((j.val:ℝ)+1)^γ:=by
  obtain ⟨B,b0,W,wp,blk,raw,ord,noise,J,g⟩:=raw_physical_Kac_family F ν H H0 H2 hg mom
  let _ :IsProbabilityMeasure W:=wp
  obtain ⟨C,c0,I,J'⟩:=priced_physical_rows F W blk noise b0 J
  exact ⟨C,c0,W,wp,raw,ord,g,I,J'⟩
#print axioms original_posterior_rate
end KiwiLean.R033
