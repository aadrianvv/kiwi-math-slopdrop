import KiwiLean.R007.AtomicUniform
import KiwiLean.R007.SideConditioned
import KiwiLean.R007.DurfeeDominance
/-! The pushforward of the genuine uniform partition and product-of-two
uniform partitions. Their ordered dominance probabilities are the identical
events on the Boltzmann arrays conditioned on exact size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory YoungDiagram Set
open scoped ENNReal
local instance (n:ℕ):MeasurableSpace (Nat.Partition n) := ⊤
local instance (n:ℕ):DiscreteMeasurableSpace (Nat.Partition n) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)
instance : Countable DurfeeCode := Countable.of_injective
  (fun s:DurfeeCode=>(⟨s.d,s.counts⟩:Σd,ArrayPair d)) (by
    rintro ⟨d,v⟩ ⟨e,w⟩ h; cases h; rfl)
def encodePart {n:ℕ}(p:Nat.Partition n):DurfeeCode := (codesAtSize n p).val
@[simp] theorem encode_shape {n:ℕ}(p:Nat.Partition n):(encodePart p).shape=ofPartition p := by
  let d:=side (ofPartition p)
  let u:{μ:YoungDiagram // side μ=d}:=⟨ofPartition p,rfl⟩
  change ((sideArrays d).symm ((sideArrays d) u)).val=(ofPartition p)
  rw [Equiv.symm_apply_apply]
theorem partition_uniform_arrays (q:Tilt)(n:ℕ):
    (uniformOn (Set.univ:Set (Nat.Partition n))).map encodePart=cond (boltzLaw q) (atArea n) := by
  rw [map_uniform_range _ (Subtype.val_injective.comp (codesAtSize n).injective),boltz_conditioned_size]
  congr 1
  ext u
  constructor
  · rintro ⟨p,rfl⟩; exact (codesAtSize n p).property
  · intro hu
    exact ⟨(codesAtSize n).symm ⟨u,hu⟩,congrArg Subtype.val ((codesAtSize n).apply_symm_apply ⟨u,hu⟩)⟩
def testPair (z:DurfeeCode×DurfeeCode):Prop :=
  (∀k≤max z.1.d z.2.d,z.2.rowTest k≤z.1.rowTest k) ∧
  (∀k≤max z.1.d z.2.d,z.1.colTest k≤z.2.colTest k)
def orderedProbability (n:ℕ):ℝ≥0∞ :=
  let U:=uniformOn (Set.univ:Set (Nat.Partition n))
  U.prod U {p|Dominates (ofPartition p.1) (ofPartition p.2)}
theorem comparison_conditional_probability (q:Tilt)(n:ℕ):
    orderedProbability n =
      (cond (boltzLaw q) (atArea n)).prod (cond (boltzLaw q) (atArea n)) {z|testPair z} := by
  rw [←partition_uniform_arrays q n,Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  unfold orderedProbability
  congr 1
  ext p
  change Dominates (ofPartition p.1) (ofPartition p.2) ↔ testPair (encodePart p.1,encodePart p.2)
  have E: (encodePart p.1).area=(encodePart p.2).area := ((codesAtSize n p.1).property).trans ((codesAtSize n p.2).property).symm
  simpa only [testPair,encode_shape] using pair_array_comparison (encodePart p.1) (encodePart p.2) E
#print axioms partition_uniform_arrays
#print axioms comparison_conditional_probability
end KiwiLean.R007