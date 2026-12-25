import KiwiLean.R033.SignedPrimitiveLaw
import KiwiLean.R033.PhysicalInterleaveLaw
import KiwiLean.R033.PhysicalMarkDefs
import KiwiLean.R033.SignedNumericRate
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem signed_blocks_of_maximal_paths (F:FBM (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν) {γ:ℝ} (cells:∀M:ℝ,0≤M→∃A:ℝ,0<A ∧ ∀i:ℕ,sqrt (2*(2:ℝ)^i*M)≤A*((2:ℝ)^i/((i:ℝ)+1)^γ)) (paths:∃C:ℝ,0<C ∧ ∀i:ℕ,∃P:Measure (PairPaths (2^i)), IsProbabilityMeasure P ∧
       MeasurePreserving Prod.fst P (Measure.pi (fun _:Fin (2^i)=>ν)) ∧
       MeasurePreserving Prod.snd P (Measure.pi (fun _:Fin (2^i)=>gaussianReal 0 1)) ∧
       (∫v,pathLoss v ∂P) ≤ C*(2:ℝ)^i/((i:ℝ)+1)^γ):
    ∃C:ℝ,0<C ∧ ∀i:ℕ,∃Q:Measure (SignBlock F (2^i)), IsProbabilityMeasure Q ∧
       MeasurePreserving Prod.fst Q (F.μ.prod F.μ) ∧
       MeasurePreserving (fun z:SignBlock F (2^i)=>interleavePair _ (z.2.1.1,z.2.2.1)) Q (Measure.pi (fun _:Fin ((2^i)*2)=>ν)) ∧
       Integrable (fun z=>physicalMark F (2^i) z^2) Q ∧
       (∫z,physicalMark F (2^i) z^2 ∂Q)≤C/((i:ℝ)+1)^γ ∧
       ∀ᵐ z ∂Q,fullPrimitiveMatch F (2^i) z:=by
  obtain ⟨C,c0,J⟩:=paths
  let M:ℝ:=∫w,‖F.block 1 w‖^4 ∂F.μ
  have m0:0≤M:=integral_nonneg (fun _=>by positivity)
  obtain ⟨A,a0,K⟩:=cells M m0
  refine ⟨(8*C+128*A)/2,by positivity,?_⟩
  intro i
  obtain ⟨P,hP,raw,gauss,bd⟩:=J i
  let _ : IsProbabilityMeasure P:=hP
  obtain ⟨Q,hQ,wQ,vQ,I,price,ae⟩:=true_two_sign_primitives F (n:=2^i) (by positivity) P ν H raw gauss
  let _ : IsProbabilityMeasure Q:=hQ
  refine ⟨Q,hQ,wQ,physical_interleave_law ν P Q Prod.snd Prod.fst raw vQ,?_,?_,ae⟩
  · simp only [physicalMark_sq]
    exact I.div_const _
  · simp only [physicalMark_sq,integral_div,Nat.cast_pow,Nat.cast_ofNat]
    exact signed_numeric_rate (by positivity) bd (K i) (by simpa only [Nat.cast_pow,Nat.cast_ofNat,M] using price)
#print axioms signed_blocks_of_maximal_paths
end KiwiLean.R033
