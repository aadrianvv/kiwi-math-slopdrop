import Mathlib.MeasureTheory.Constructions.Pi
/-! Regrouping disjoint true physical cells into dyadic windows preserves the whole
product measure, including arbitrary truncated packet lengths. No independence
of whole blocks is assumed merely from pairwise independence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set MeasureTheory
open scoped ENNReal
variable {B:Type*} [Fintype B] {I:B→Type*} [∀b,Fintype (I b)] {Y:Type*} [MeasurableSpace Y]
abbrev packetCurry : ((Sigma I)→Y) ≃ᵐ ((b:B)→I b→Y) :=
  MeasurableEquiv.piCurry (fun (_:B) _=>Y)

theorem independent_packet_curry (μ:(b:B)→I b→Measure Y) [∀b i,IsProbabilityMeasure (μ b i)]:
  MeasurePreserving (packetCurry (B:=B) (I:=I) (Y:=Y)) (Measure.pi fun j:Sigma I=>μ j.1 j.2)
    (Measure.pi fun b=>Measure.pi (μ b)):=by
  let e:=packetCurry (B:=B) (I:=I) (Y:=Y)
  have h:MeasurePreserving e.symm (Measure.pi fun b=>Measure.pi (μ b)) (Measure.pi fun j:Sigma I=>μ j.1 j.2):=by
    refine ⟨e.symm.measurable,(Measure.pi_eq (fun s ms=>?_)).symm⟩
    rw [MeasurableEquiv.map_apply]
    have pre:e.symm ⁻¹' (univ.pi s) = univ.pi (fun b=>univ.pi (fun i=>s ⟨b,i⟩)):=by
      ext z
      simp only [mem_preimage,mem_pi,mem_univ,true_implies]
      exact ⟨fun h b i=>h ⟨b,i⟩,fun h ⟨b,i⟩=>h b i⟩
    rw [pre,Measure.pi_pi]
    simp only [Measure.pi_pi]
    exact (Fintype.prod_sigma (fun j:Sigma I=>μ j.1 j.2 (s j))).symm
  exact h.symm
#print axioms independent_packet_curry
end KiwiLean.R007.BlockApprox
