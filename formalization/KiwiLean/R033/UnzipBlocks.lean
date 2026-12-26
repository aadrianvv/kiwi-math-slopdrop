import KiwiLean.R033.InitialReplace

/-! Pairing independent streams preserves independence between blocks, including blocks of varying dimension. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open MeasurableSpace Measure

def unzipBlocks {ι : Type} (X Y : ι → Type) [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] :
    ((i : ι) → X i × Y i) ≃ᵐ ((i : ι) → X i) × ((i : ι) → Y i) where
  toFun := fun z => (fun i => (z i).1,fun i => (z i).2)
  invFun := fun z i => (z.1 i,z.2 i)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := (Measurable.of_eval fun i => (measurable_pi_apply i).fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  measurable_invFun := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)

theorem unzipBlocks_preserving {ι : Type} [Fintype ι] (X Y : ι → Type)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (unzipBlocks X Y) (Measure.pi (fun i => (μ i).prod (ν i)))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine ⟨(unzipBlocks X Y).measurable,?_⟩
  have l := FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)
  have r := FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi) (l.prod r) ?_).symm
  · exact (generateFrom_eq_prod generateFrom_pi generateFrom_pi
      l.isCountablySpanning r.isCountablySpanning).symm
  rintro _ ⟨_,⟨s,_,rfl⟩,_,⟨t,_,rfl⟩,rfl⟩
  have eq : unzipBlocks X Y ⁻¹' (univ.pi s ×ˢ univ.pi t) =
      univ.pi (fun i => s i ×ˢ t i) := by
    ext x
    simp [unzipBlocks,Set.mem_pi,forall_and]
  rw [MeasurableEquiv.map_apply,eq]
  simp_rw [pi_pi,prod_prod,pi_pi,Finset.prod_mul_distrib]

#print axioms unzipBlocks_preserving
end KiwiLean.R033
