import KiwiLean.R033.MeshPrimitive
import KiwiLean.R033.PhysicalParityLaw
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem true_two_sign_primitives (F:FBM (1/2)){n:ℕ}(hn:0<n)(P:Measure (PairPaths n))[IsProbabilityMeasure P]
    (ν:Measure ℝ)[IsProbabilityMeasure ν] (x2:MemLp (fun x:ℝ=>x) 2 ν)
    (raw:MeasurePreserving Prod.fst P (Measure.pi (fun _:Fin n=>ν)))
    (normal:MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin n=>gaussianReal 0 1))):
    ∃Q:Measure (SignBlock F n),IsProbabilityMeasure Q ∧
      MeasurePreserving Prod.fst Q (F.μ.prod F.μ) ∧ MeasurePreserving Prod.snd Q (P.prod P) ∧
      Integrable (signBlockPrice F n) Q ∧
      (∫z,signBlockPrice F n z ∂Q)≤8*(∫v,pathLoss v ∂P)+128*sqrt ((2*(n:ℝ))*(∫w,‖F.block 1 w‖^4 ∂F.μ)) ∧
      ∀ᵐ z ∂Q,fullPrimitiveMatch F n z:=by
  obtain ⟨Q,hQ,wQ,vQ,J,price,cells⟩:=true_physical_parity_law F hn P ν x2 raw normal
  refine ⟨Q,hQ,wQ,vQ,J,price,?_⟩
  filter_upwards [cells] with z eq
  exact mesh_primitive_match F hn z eq

theorem sign_price_nonnegative (F:FBM (1/2))(n:ℕ)(z:SignBlock F n):0≤signBlockPrice F n z:=by
  unfold signBlockPrice pathLoss finiteGap brownPrice cellEnvelopeSq;positivity
#print axioms true_two_sign_primitives
end KiwiLean.R033
