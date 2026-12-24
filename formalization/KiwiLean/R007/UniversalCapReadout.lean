import KiwiLean.R007.UniversalRawSpan
import KiwiLean.R007.RawWhiteTranslation
import KiwiLean.R007.RawPositionSpan
/-! One and the same Borel position test recovers a given compactly
supported raw noise at every translated microscopic or macroscopic end,
for either the truncated or stationary field. In particular its choice
does not depend on the conditioned horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem translate_noise_cell (c t h:ℝ):whiteShift c (cellLoad t h)=cellLoad (c+t) h:=by
  simp only [cellLoad,map_sub,map_smul,shifted_load,add_assoc,add_sub_assoc]

def observedAt : Option ℝ → ℝ → Driving
  | none => load
  | some T => interior T

theorem universal_cap_readout {I:Type*} {Ω:I→Type} [∀i,MeasurableSpace (Ω i)]
    {P:∀i,Measure (Ω i)} (J:∀i,Driving →ₗᵢ[ℝ] Lp ℝ 2 (P i)) (c:I→ℝ) (o:I→Option ℝ)
    {a b:ℝ} (ins:∀i T,o i=some T→0≤c i+a ∧ c i+b≤T) {u:Driving}
    (hu:u∈(Submodule.span ℝ (compactCells a b)).topologicalClosure):
    ∃ B:(Icc a b→ℝ)→ℝ,Measurable B ∧ ∀i,∀ᵐw ∂P i,
    B (fun t:Icc a b=>J i (observedAt (o i) (c i+t.val)) w)=J i (whiteShift (c i) u) w:=by
  let L:=fun i=>(J i).comp (whiteShift (c i))
  let record:=fun i (w:Ω i) (t:Icc a b)=>J i (observedAt (o i) (c i+t.val)) w
  apply read_closed_span_simultaneously L record _ hu
  rintro v ⟨t,h,h0,l,r,rfl⟩
  let p:Icc a b:=⟨t,by constructor <;> linarith⟩
  let q:Icc a b:=⟨t+h,by constructor <;> linarith⟩
  let z:Icc a b:=⟨t-h,by constructor <;> linarith⟩
  let k:=exp (h/2)+exp (-h/2)
  refine ⟨fun f=>k*f p-f q-f z,((measurable_const.mul (measurable_pi_apply p)).sub
    (measurable_pi_apply q)).sub (measurable_pi_apply z),fun i=>?_⟩
  change ∀ᵐw ∂P i,k*(record i w p)-record i w q-record i w z=J i (whiteShift (c i) (cellLoad t h)) w
  rw [translate_noise_cell]
  cases e:o i with
  | none =>
    simpa only [record,e,observedAt,k,p,q,z,add_assoc,add_sub_assoc] using (noise_cell_readout (J i) (c i+t) h).symm
  | some T =>
    obtain ⟨a0,bT⟩:=ins i T e
    simpa only [record,e,observedAt,k,p,q,z,add_assoc,add_sub_assoc] using
      (finite_noise_cell_readout (J i) h0 (by linarith : 0≤c i+t-h) (by linarith : c i+t+h≤T)).symm
#print axioms translate_noise_cell
#print axioms universal_cap_readout
end KiwiLean.R007.Gaussian
