import KiwiLean.R033.OrdinaryPhysicalKac
import KiwiLean.R033.ObservableFourReference
/-! Original iid coefficients, physical Brownian approximation marks and
the four reference processes all live on one law. No conditional kernel
between the readouts and the polynomial is postulated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem physical_original_and_four (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
      (∀n h:ℕ,MeasurePreserving (wholeEndRead (ordinaryPhysicalStream F) n h)
       (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν))) ∧
      (∀i:ℕ,Integrable (fun w:DyadicWorld F=>physicalMark F (2^i) (w i)^2) W ∧
        (∫w,physicalMark F (2^i) (w i)^2 ∂W)≤C/((i:ℝ)+1)^γ) ∧
      (∀ᵐ w ∂W,∀i:ℕ,fullPrimitiveMatch F (2^i) (w i)) ∧
      ∀h:ℕ,∃Q:PathLaw (windowKernel 2 ((h:ℝ)+2)),∃p:(Fin 3→DyadicWorld F)→(Q.Ω×Q.Ω)×(Q.Ω×Q.Ω),
       MeasurePreserving p (Measure.pi (fun _:Fin 3=>W)) ((Q.μ.prod Q.μ).prod (Q.μ.prod Q.μ)) ∧
       ∀(z:Fin 3→DyadicWorld F)(rev sg:Bool)(t:ℝ),Q.X t (fourPick rev sg (p z))=
         ∑i∈range (prefixCover h),ordinaryRefPulse F i ((h:ℝ)+2)
            (pairPick sg (((if rev then z 1 else z 0) i).1)) t:=by
  obtain ⟨C,c0,W,wp,blk,_raw,ord,noise,J,g⟩:=raw_physical_Kac_family F ν H H0 H2 hg mom
  let _ :IsProbabilityMeasure W:=wp
  let e:=fun (i:ℕ)(v:DyadicWorld F)=>(v i).1
  have I:iIndepFun e W:=blk.comp (fun i (x:SignBlock F (2^i))=>x.1) (fun _=>measurable_fst)
  exact ⟨C,c0,W,wp,ord,J,g,fun h=>physical_four_reference F W e I noise h⟩
#print axioms physical_original_and_four
end KiwiLean.R033
