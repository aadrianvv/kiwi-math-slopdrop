import Mathlib.MeasureTheory.Constructions.Pi
/-! Pair each variable-length block with its OWN independent auxiliary seed.
This dependent version of the finite-product rearrangement prevents accidentally
sharing one uniform between all physical dyadic packets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
variable {B:Type*} [Fintype B] {X Y E:B→Type*} [∀b,MeasurableSpace (X b)]
  [∀b,MeasurableSpace (Y b)] [∀b,MeasurableSpace (E b)]
def splitPacket : ((b:B)→X b×Y b) ≃ᵐ (((b:B)→X b)×((b:B)→Y b)) where
  toEquiv := {toFun:=fun z=>(fun b=>(z b).1,fun b=>(z b).2),invFun:=fun z b=>(z.1 b,z.2 b),
              left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  measurable_toFun := (Measurable.of_eval (fun b=>measurable_fst.comp (measurable_pi_apply b))).prodMk
    (Measurable.of_eval (fun b=>measurable_snd.comp (measurable_pi_apply b)))
  measurable_invFun := Measurable.of_eval (fun b=>((measurable_pi_apply b).comp measurable_fst).prodMk
     ((measurable_pi_apply b).comp measurable_snd))

theorem split_packet_product (μ:(b:B)→Measure (X b))(ν:(b:B)→Measure (Y b))
    [∀b,IsProbabilityMeasure (μ b)] [∀b,IsProbabilityMeasure (ν b)]:
    MeasurePreserving (splitPacket (X:=X) (Y:=Y)) (Measure.pi fun b=>(μ b).prod (ν b))
      ((Measure.pi μ).prod (Measure.pi ν)):=by
  let e:=splitPacket (X:=X) (Y:=Y)
  refine ⟨e.measurable,?_⟩
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i=>(μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi fun i=>(ν i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi fun i=>(μ i).toFiniteSpanningSetsIn).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi fun i=>(ν i).toFiniteSpanningSetsIn).isCountablySpanning
  · rintro _ ⟨s,⟨s,_,rfl⟩,⟨_,⟨t,_,rfl⟩,rfl⟩⟩
    rw [MeasurableEquiv.map_apply]
    have pre:e ⁻¹' (univ.pi s ×ˢ univ.pi t)=univ.pi (fun i=>s i ×ˢ t i):=by
      ext z
      simp only [mem_preimage,mem_prod,mem_pi,mem_univ,forall_true_left]
      exact ⟨fun h i=>⟨h.1 i,h.2 i⟩,fun h=>⟨fun i=>(h i).1,fun i=>(h i).2⟩⟩
    rw [pre]
    simp_rw [pi_pi,prod_prod,pi_pi,Finset.prod_mul_distrib]

theorem all_local_decoders (G:(b:B)→Measure (X b))(U:(b:B)→Measure (Y b))(H:(b:B)→Measure (E b))
    [∀b,IsProbabilityMeasure (G b)] [∀b,IsProbabilityMeasure (U b)] [∀b,IsProbabilityMeasure (H b)]
    (f:(b:B)→X b×Y b→E b)(good:∀b,MeasurePreserving (f b) ((G b).prod (U b)) (H b)):
    MeasurePreserving (fun z:((b:B)→X b)×((b:B)→Y b)=>fun b=>f b (z.1 b,z.2 b))
      ((Measure.pi G).prod (Measure.pi U)) (Measure.pi H):=
    (measurePreserving_pi (fun b=>(G b).prod (U b)) H good).comp (split_packet_product G U).symm
#print axioms all_local_decoders
end KiwiLean.R007.BlockApprox
