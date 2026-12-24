import KiwiLean.R418.ModelTupleOrders
import KiwiLean.R418.FiniteRateOrdinaryStability
import KiwiLean.R418.ClassificationReduction

/-! Precisely where the genuine deep structural classification remains. The ordinary
stability and failure of coding of the *whole actual quotient theory* are theorems below,
not caller-supplied. Its action is the fully verified omega-categorical canonical action.
The general Cameron limits follow if one supplies just the classical nonnumerical
stable-no-coding cellularity theorem. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology FirstOrder
universe u
variable {α : Type u}

/-- Actual model-theoretic stability (arbitrary tuple/tuple order property in every
model of the complete canonical theory) together with absence of ordinary coding in
that theory. Both facts are derived solely from genuine orbit hypotheses. -/
theorem genuine_quotient_theory_stable_no_coding [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q) [Infinite (GenuineComponents G ℚ)]
    (finite : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤) :
    TheoryStableByOrder (actionLanguage Q) ((actionLanguage Q).completeTheory (GenuineComponents G ℚ)) ∧
    ¬TheoryHasCoding (actionLanguage Q) ((actionLanguage Q).completeTheory (GenuineComponents G ℚ)) := by
  have qfin (n) : Finite (TupleOrbits Q (GenuineComponents G ℚ) n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cover n).some
    exact Finite.of_injective e e.injective
  refine ⟨fun _ _ ψ half=>component_finite_rate_no_tuple_order G oligo Q cover finite ψ (tuple_order_in_original Q qfin ψ half),?_⟩
  rintro ⟨p,ψ,h⟩
  apply (component_finite_rate_forbids_patterns G oligo Q cover finite).2 p 1 1 ψ
  intro m
  obtain ⟨N,t,A,B,C,c⟩ := h m
  exact formula_grid_in_original Q qfin N ψ t A B C c

theorem quotient_cellular_of_stable_no_coding [Countable α] [Infinite α]
    (outside : StableNoCodingCellularity.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) : QuotientCellularClassificationInput G := by
  classical
  intro inf _ finite
  let β := GenuineComponents G ℚ
  let : Countable β := Quotient.countable
  let : Infinite β := inf
  let Q := finiteAgreementClosure (componentAction G ℚ).range
  let L := actionLanguage Q
  have cont : (componentAction G ℚ).range≤Q := le_finiteAgreementClosure _
  have qfin (n) : Finite (TupleOrbits Q β n) := by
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

/-- Full Cameron limits in the original ranges on arbitrary infinite degrees, with only
Baldwin–Shelah plus Bodor's structural implication for stable non-coding theories left.
No arbitrary tuple instability dichotomy or singleton-order theorem is assumed. -/
theorem cameron_limits_of_stable_no_coding_structure [Infinite α] [DecidableEq α]
    (outside : StableNoCodingCellularity.{u}) (G:Subgroup (Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) :
    (∃A:ℝ≥0∞,Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) := by
  classical
  obtain ⟨D,count,inf,K,fin,counts⟩ := countable_model_orbit_counts G oligo
  let : Countable D := count.to_subtype; let : Infinite D := inf.to_subtype
  have classK := quotient_cellular_of_stable_no_coding outside K fin
  have L : tupleOrbitSeq K D=tupleOrbitSeq G α := funext (fun n=>by simp only [tupleOrbitSeq,(counts n).1])
  have U : setOrbitSeq K D=setOrbitSeq G α := funext (fun n=>by simp only [setOrbitSeq,(counts n).2])
  rw [←L,←U]
  refine ⟨⟨_,labelled_limit_from_cellular_quotient K fin classK⟩,⟨_,actual_set_liminf_one_le K ?_,unlabelled_limit_from_quotient_classification K fin classK⟩⟩
  intro n
  let : Finite (TupleOrbits K D n) := fin n
  exact set_orbits_finite_of_tuple_orbits n

#print axioms genuine_quotient_theory_stable_no_coding
#print axioms cameron_limits_of_stable_no_coding_structure
end KiwiLean.R418
