import KiwiLean.R418.StronglyMinimalBlockCover
import KiwiLean.R418.StronglyMinimalCircuits
import KiwiLean.R418.StronglyMinimalTraceTransfer
import KiwiLean.R418.TupleSetComparison

/-! Full finite-vs-infinite sharp dichotomy on *every* strongly minimal canonical action,
with no cardinality restriction on the original degree, unknown limit, relative-rate
growth assumption, external classification theorem or supplied decomposition. -/
namespace KiwiLean.R418
open Finset Filter
open scoped NNReal ENNReal Topology
universe u
namespace StronglyMinimalAction
variable {α:Type u}

theorem strongly_minimal_finite_rate [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (sm:OneGenericOrbit G)
    (finite:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  classical
  obtain ⟨T⟩:=exists_countable_orbit_trace G oligo
  let D:=T.carrier
  let K:=traceAction G D
  let : Countable D:=T.countable.to_subtype
  let : Infinite D:=T.infinite.to_subtype
  have L:tupleOrbitSeq K D=tupleOrbitSeq G α:=funext (fun n=>congrArg (fun c:ℕ=>(c:ℝ≥0)/(n.factorial:ℝ≥0)) (Nat.card_congr (T.tupleEquiv n)))
  have U:setOrbitSeq K D=setOrbitSeq G α:=funext (fun n=>congrArg (fun c:ℕ=>(c:ℝ≥0)) (Nat.card_congr (T.setEquiv n)))
  have qfin (n):Finite (TupleOrbits K D n):=by
    let : Finite (TupleOrbits G α n):=oligo n
    exact Finite.of_injective _ (T.tupleEquiv n).injective
  have qsm:=one_generic_on_trace T sm
  have qlow:liminf (rootRate (tupleOrbitSeq K D)) atTop≠⊤:=by rw [L]; exact finite
  rw [←L,←U]
  exact countable_disintegrated_both_rates K qfin qsm (finite_rate_disintegrated K qfin qsm qlow)

/-- The literal original sequences have exactly one of two possible limit pairs:
(0,1) in the finite-rate regime and (+∞,+∞) otherwise. -/
theorem strongly_minimal_cameron_dichotomy [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (sm:OneGenericOrbit G) :
    (Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1)) ∨
    (Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 ⊤) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 ⊤)) := by
  by_cases top:liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤
  · have one:⊤≤liminf (rootRate (tupleOrbitSeq G α)) atTop:=top.ge
    have two:=one.trans (labelled_liminf_le_unlabelled_liminf oligo)
    exact Or.inr ⟨tendsto_of_le_liminf_of_limsup_le one le_top,tendsto_of_le_liminf_of_limsup_le two le_top⟩
  · exact Or.inl (strongly_minimal_finite_rate G oligo sm top)

#print axioms strongly_minimal_cameron_dichotomy

end StronglyMinimalAction
end KiwiLean.R418
