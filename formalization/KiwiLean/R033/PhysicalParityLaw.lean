import KiwiLean.R033.SignMeshes
import KiwiLean.R033.ParityBrownianLift
import KiwiLean.R033.SignBlockMoment
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem true_physical_parity_law (F:FBM (1/2)){n:ℕ}(hn:0<n)(P:Measure (PairPaths n))[IsProbabilityMeasure P]
    (ν:Measure ℝ)[IsProbabilityMeasure ν] (x2:MemLp (fun x:ℝ=>x) 2 ν)
    (raw:MeasurePreserving Prod.fst P (Measure.pi (fun _:Fin n=>ν)))
    (normal:MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin n=>gaussianReal 0 1))):
    ∃Q:Measure (SignBlock F n),IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q (F.μ.prod F.μ) ∧ MeasurePreserving Prod.snd Q (P.prod P) ∧
      Integrable (signBlockPrice F n) Q ∧
      (∫z,signBlockPrice F n z ∂Q)≤8*(∫v,pathLoss v ∂P)+128*sqrt ((2*(n:ℝ))*(∫w,‖F.block 1 w‖^4 ∂F.μ)) ∧
      ∀ᵐ z ∂Q,exactEvenCells F z:=by
  obtain ⟨Q,hQ,wQ,vQ,pair⟩:=@physical_parity_coupling F n P (show IsProbabilityMeasure P from inferInstance) normal
  let _ : IsProbabilityMeasure Q:=hQ
  have v2:MemLp (fun x:ℝ=>x) 2 (gaussianReal 0 1):=memLp_id_gaussianReal' 2 (by norm_num)
  have I:Integrable (@pathLoss n) P:=finiteGap_integrable Prod.fst Prod.snd measurable_fst measurable_snd
    (fun j=>x2.comp_measurePreserving ((measurePreserving_eval _ j).comp raw))
    (fun j=>v2.comp_measurePreserving ((measurePreserving_eval _ j).comp normal))
  obtain ⟨J,price⟩:=@sign_price_integral F n hn P (show IsProbabilityMeasure P from inferInstance) Q hQ vQ wQ I
  have zero:∀ᵐ w ∂F.μ,F.B 0 w=0:=F.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have W₁:MeasurePreserving (fun z:SignBlock F n=>z.1.1) Q F.μ:=measurePreserving_fst.comp wQ
  have W₂:MeasurePreserving (fun z:SignBlock F n=>z.1.2) Q F.μ:=measurePreserving_snd.comp wQ
  refine ⟨Q,hQ,wQ,vQ,J,price,?_⟩
  filter_upwards [pair,W₁.quasiMeasurePreserving.ae zero,W₂.quasiMeasurePreserving.ae zero] with z eq i0 j0
  have plus(j:ℕ)(hj:j<n):F.B (2*((j:ℝ)+1)) z.1.1-F.B (2*(j:ℝ)) z.1.1=
        zeroExtend z.2.1.2 j+zeroExtend z.2.2.2 j:=by
    simp only [zeroExtend,dite_eq_left hj]
    exact (congrFun (congrArg Prod.fst eq) (⟨j,hj⟩:Fin n)).symm
  have minus(j:ℕ)(hj:j<n):F.B (2*((j:ℝ)+1)) z.1.2-F.B (2*(j:ℝ)) z.1.2=
        zeroExtend z.2.1.2 j-zeroExtend z.2.2.2 j:=by
    simp only [zeroExtend,dite_eq_left hj]
    exact (congrFun (congrArg Prod.snd eq) (⟨j,hj⟩:Fin n)).symm
  exact ⟨i0,j0,plus,minus⟩
#print axioms true_physical_parity_law
end KiwiLean.R033
