import KiwiLean.R418.NativeHereditaryPartitions
import KiwiLean.R418.StableQuotientReduction
import KiwiLean.R418.OrdinaryRadiiLabelled
import KiwiLean.R418.OrdinaryRadiusSetEndpoint

/-! End-to-end Cameron reduction avoiding the full group coordinatisation theorem for
cellular actions: a finite-height native congruence partition from the stable noncoding
theory is enough. Weighted-radius induction allows arbitrary inter-fibre twisting. The
classical theorem recognizing that partition in *every* such theory is not asserted. -/
namespace KiwiLean.R418
open Filter FirstOrder
open scoped NNReal ENNReal Topology FirstOrder
universe u
variable {α:Type u}

def StableNoCodingNativePartition : Prop :=
  ∀ (L:Language.{0,u}) [L.IsRelational] [Countable L.Symbols] (β:Type u)
    [L.Structure β] [Countable β] [Infinite β] (Q:Subgroup (_root_.Equiv.Perm β)),
    Cardinal.aleph0.{u}.Categorical (L.completeTheory β) →
    (∀g : _root_.Equiv.Perm β,g∈Q ↔ ∃e:β ≃[L] β,e.toEquiv=g) →
    TheoryStableByOrder L (L.completeTheory β) → ¬TheoryHasCoding L (L.completeTheory β) →
    OmegaShell.HereditaryNativePartition Q

/-- Only the traditional structural assertion on omega-categorical stable theories
omitting coding; none of the growth or finite-matching consequences are assumptions. -/
theorem native_quotient_of_stable_no_coding [Countable α] [Infinite α]
    (outside : StableNoCodingNativePartition.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) :
    let Q:=finiteAgreementClosure (componentAction G ℚ).range
    Infinite (GenuineComponents G ℚ) → liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤ →
      OmegaShell.HereditaryNativePartition Q := by
  classical
  intro _ inf finite
  let β := GenuineComponents G ℚ
  let : Countable β := Quotient.countable
  let : Infinite β := inf
  let Q := finiteAgreementClosure (componentAction G ℚ).range
  let L := actionLanguage Q
  have cont : (componentAction G ℚ).range≤Q := le_finiteAgreementClosure _
  have qfin (n):Finite (TupleOrbits Q β n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cont n).some
    exact Finite.of_injective e e.injective
  have th := genuine_quotient_theory_stable_no_coding G oligo Q cont finite
  let : L.IsRelational := fun _=>inferInstanceAs (IsEmpty Empty)
  let : ∀n,Finite (L.Relations n) := fun n=>finite_assignment_orbits Q (Fin n) (qfin _)
  let : Countable L.Symbols := by
    change Countable ((Σ n : ℕ,Empty) ⊕ (Σ n : ℕ,L.Relations n)); infer_instance
  apply outside L β Q (canonical_countable_categoricity Q qfin) _ th.1 th.2
  intro g
  simpa only [show finiteAgreementClosure Q=Q from finiteAgreementClosure_idempotent _] using closure_iff_canonical_automorphism Q g

theorem cameron_limits_of_component_radii [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n))
    (R:let Q:=finiteAgreementClosure (componentAction G ℚ).range
       Infinite (GenuineComponents G ℚ) → liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤ →
       HasOrdinaryRadii Q) :
    (∃A:ℝ≥0∞,Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) := by
  refine ⟨⟨_,labelled_limit_from_quotient_classification G oligo (fun inf _ finite=>(entire_tuple_of_ordinary_radii (R inf finite)).2)⟩,
    ⟨_,actual_set_liminf_one_le G ?_,unlabelled_limit_from_quotient_radii G oligo R⟩⟩
  intro n
  let : Finite (TupleOrbits G α n) := oligo n
  exact set_orbits_finite_of_tuple_orbits n

/-- For *recognised* components the external structural theorem is completely absent. -/
theorem cameron_limits_on_native_components [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (H:OmegaShell.HereditaryNativePartition
      (finiteAgreementClosure (componentAction G ℚ).range)) :
    (∃A:ℝ≥0∞,Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) :=
  cameron_limits_of_component_radii G oligo (fun _ _=>H.ordinary_radii)

theorem cameron_limits_of_native_stable_structure [Infinite α] [DecidableEq α]
    (outside : StableNoCodingNativePartition.{u}) (G:Subgroup (Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) :
    (∃A:ℝ≥0∞,Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) := by
  classical
  obtain ⟨D,count,inf,K,fin,counts⟩ := countable_model_orbit_counts G oligo
  let : Countable D := count.to_subtype; let : Infinite D := inf.to_subtype
  have L : tupleOrbitSeq K D=tupleOrbitSeq G α := funext (fun n=>by simp only [tupleOrbitSeq,(counts n).1])
  have U : setOrbitSeq K D=setOrbitSeq G α := funext (fun n=>by simp only [setOrbitSeq,(counts n).2])
  rw [←L,←U]
  exact cameron_limits_of_component_radii K fin (fun i f=>(native_quotient_of_stable_no_coding outside K fin i f).ordinary_radii)

#print axioms cameron_limits_on_native_components
#print axioms cameron_limits_of_native_stable_structure
end KiwiLean.R418
