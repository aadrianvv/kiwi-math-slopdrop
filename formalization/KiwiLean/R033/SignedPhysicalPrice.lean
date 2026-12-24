import KiwiLean.R033.SignMeshPrice
import KiwiLean.R033.PhysicalParityLaw
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem true_two_sign_transforms (F:FBM (1/2)){n:ℕ}(hn:0<n)(P:Measure (PairPaths n))[IsProbabilityMeasure P]
    (ν:Measure ℝ)[IsProbabilityMeasure ν] (x2:MemLp (fun x:ℝ=>x) 2 ν)
    (raw:MeasurePreserving Prod.fst P (Measure.pi (fun _:Fin n=>ν)))
    (normal:MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin n=>gaussianReal 0 1))):
    ∃Q:Measure (SignBlock F n),IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q (F.μ.prod F.μ) ∧ MeasurePreserving Prod.snd Q (P.prod P) ∧
      Integrable (signBlockPrice F n) Q ∧
      (∫z,signBlockPrice F n z ∂Q)≤8*(∫v,pathLoss v ∂P)+128*sqrt ((2*(n:ℝ))*(∫w,‖F.block 1 w‖^4 ∂F.μ)) ∧
      ∀ᵐ z ∂Q,∀m:ℕ,0<m→m≤n→∀q:ℝ,∀b:Bool,∀t:ℝ,
        let s:ℝ:=if b then -1 else 1
        let w:=if b then z.1.2 else z.1.1
        |(∑j:Fin m⊕Fin m,pulse t (signPosition m q j)*signLetter m (zeroExtend z.2.1.1) (zeroExtend z.2.2.1) s j)-
          brownianPulse F (a:=q) (b:=q+2*(m:ℝ)) (le_add_of_nonneg_right (by positivity)) t w|≤pulse t q*sqrt (signBlockPrice F n z):=by
  obtain ⟨Q,hQ,wQ,vQ,J,price,cells⟩:=true_physical_parity_law F hn P ν x2 raw normal
  refine ⟨Q,hQ,wQ,vQ,J,price,?_⟩
  filter_upwards [cells] with z eq
  exact mesh_actual_read F z eq
#print axioms true_two_sign_transforms
end KiwiLean.R033
