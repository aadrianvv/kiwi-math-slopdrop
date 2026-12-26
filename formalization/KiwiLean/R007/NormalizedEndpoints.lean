import KiwiLean.R007.CoupledUniform
import KiwiLean.R007.GraphicalCharacterization
/-! Genuine finite probabilities in R007 on all ordinary partitions of n,
with actual simple graphs and independent geometric-coordinate statistics. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory YoungDiagram Set
open scoped ENNReal
local instance (n:ℕ):MeasurableSpace (Nat.Partition n) := ⊤
local instance (n:ℕ):DiscreteMeasurableSpace (Nat.Partition n) :=
  inferInstanceAs (@DiscreteMeasurableSpace (Nat.Partition n) ⊤)
def graphicalProbability (n:ℕ):ℝ≥0∞ :=
  (uniformOn (Set.univ:Set (Nat.Partition n))) {p|IsGraphical (ofPartition p)}
def conjugateProbability (n:ℕ):ℝ≥0∞ :=
  (uniformOn (Set.univ:Set (Nat.Partition n))) {p|Dominates (ofPartition p.conjugate) (ofPartition p)}
def gapTests (shift:ℕ→ℕ)(u:DurfeeCode):Prop :=
  ∀k≤u.d,cappedMass k u.counts.1+shift k≤cappedMass k u.counts.2
theorem graphical_conditional_probability (q:Tilt){n:ℕ}(hn:Even n):
    graphicalProbability n = cond (boltzLaw q) (atArea n) {u|gapTests id u} := by
  rw [←partition_uniform_arrays q n,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  unfold graphicalProbability
  apply congrArg (fun s:Set (Nat.Partition n)=>(uniformOn (Set.univ:Set (Nat.Partition n))) s)
  ext p
  change IsGraphical (ofPartition p) ↔ gapTests id (encodePart p)
  rw [←encode_shape p,graphical_code_iff,show (encodePart p).area=n from (codesAtSize n p).property]
  exact and_iff_right hn
theorem conjugate_conditional_probability (q:Tilt)(n:ℕ):
    conjugateProbability n = cond (boltzLaw q) (atArea n) {u|gapTests (fun _=>0) u} := by
  rw [←partition_uniform_arrays q n,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  unfold conjugateProbability
  apply congrArg (fun s:Set (Nat.Partition n)=>(uniformOn (Set.univ:Set (Nat.Partition n))) s)
  ext p
  change Dominates (ofPartition p.conjugate) (ofPartition p) ↔ gapTests (fun _=>0) (encodePart p)
  have E:ofPartition p.conjugate=(ofPartition p).transpose:=by simp [Nat.Partition.conjugate]
  rw [E,←encode_shape p,conjugate_array_comparison]
  simp [gapTests]
#print axioms graphical_conditional_probability
#print axioms conjugate_conditional_probability
#print axioms comparison_conditional_probability
end KiwiLean.R007