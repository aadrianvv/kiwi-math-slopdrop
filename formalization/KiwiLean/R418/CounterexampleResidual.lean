import KiwiLean.R418.ReducedPointPairCameron
import KiwiLean.R418.FirstOrderNativeCameron
import KiwiLean.R418.FactorOrbitGrowth
import KiwiLean.R418.StronglyMinimalDisintegrated
import KiwiLean.R418.StronglyMinimalCircuits
import KiwiLean.R418.StronglyMinimalCanonical

/-! Any failure of the original Cameron limits would now manufacture a genuine,
countably infinite closed quotient action which is stable in every model, omits coding,
has finite factorial-normalized lower tuple rate, has no point-transpositions or
distinct mutually algebraic points, and has an actual finite-parameter unary formula
with both infinite extent and infinite complement. No structural theorem is assumed. -/
namespace KiwiLean.R418
open Filter FirstOrder
open scoped NNReal ENNReal Topology FirstOrder
universe u
namespace CanonicalLayers
open StronglyMinimalAction IntrinsicAlgebraicity

abbrev CameronRanges {α:Type u} [DecidableEq α] (G:Subgroup (Equiv.Perm α)) : Prop :=
  (∃A:ℝ≥0∞,Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
  (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B))

/-- A classification-free obstruction. Unlike a restatement of the original failure,
the last condition of the new theory is the existence of a single splitting unary
definable set, on an action with all reducible numerical and algebraic layers removed. -/
theorem counterexample_yields_nonminimal_reduced_core {α:Type u} [Infinite α] [DecidableEq α]
    (G:Subgroup (Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) (fails:¬CameronRanges G) :
    ∃ (β:Type u) (R:Subgroup (Equiv.Perm β)),Countable β ∧ Infinite β ∧
      finiteAgreementClosure R=R ∧ (∀n,Finite (TupleOrbits R β n)) ∧
      liminf (rootRate (tupleOrbitSeq R β)) atTop≠⊤ ∧ ¬HasOrdinaryRadii R ∧ Reduced R ∧
      TheoryStableByOrder (actionLanguage R) ((actionLanguage R).completeTheory β) ∧
      ¬TheoryHasCoding (actionLanguage R) ((actionLanguage R).completeTheory β) ∧
      ∃ (p:ℕ) (u:Fin p→β) (ψ:(actionLanguage R).Formula (Fin p ⊕ Fin 1)),
        let W: Set β:={x | ψ.Realize (Sum.elim u (fun _:Fin 1=>x))}; W.Infinite ∧ Wᶜ.Infinite := by
  classical
  obtain ⟨D,countD,infD,K,finK,counts⟩:=countable_model_orbit_counts G oligo
  let : Countable D:=countD.to_subtype; let : Infinite D:=infD.to_subtype
  have L:tupleOrbitSeq K D=tupleOrbitSeq G α:=funext (fun n=>by simp only [tupleOrbitSeq,(counts n).1])
  have U:setOrbitSeq K D=setOrbitSeq G α:=funext (fun n=>by simp only [setOrbitSeq,(counts n).2])
  have bad:¬CameronRanges K:=by
    intro ok; apply fails; dsimp only [CameronRanges] at *; rwa [←L,←U]
  let X:=GenuineComponents K ℚ
  let Q:=finiteAgreementClosure (componentAction K ℚ).range
  let : Countable X:=Quotient.countable
  have cover:(componentAction K ℚ).range≤Q:=le_finiteAgreementClosure _
  have fQ (n):Finite (TupleOrbits Q X n):=by
    let : Finite (TupleOrbits K D n):=finK n
    let e:=(component_tuple_orbits_embed K ℚ Q cover n).some
    exact Finite.of_injective e e.injective
  have broken:Infinite X ∧ liminf (rootRate (tupleOrbitSeq Q X)) atTop≠⊤ ∧ ¬HasOrdinaryRadii Q:=by
    by_contra no
    apply bad
    apply cameron_limits_of_component_radii K finK
    change Infinite X→liminf (rootRate (tupleOrbitSeq Q X)) atTop≠⊤→HasOrdinaryRadii Q
    intro i f; by_contra r; exact no ⟨i,f,r⟩
  let : Infinite X:=broken.1
  obtain ⟨st,nc⟩:=genuine_quotient_theory_stable_no_coding K finK Q cover broken.2.1
  obtain ⟨β,R,cβ,cl,f,stop,_,fac,lift⟩:=exists_canonical_reduced_factor Q (finiteAgreementClosure_idempotent _) fQ
  have nr:¬HasOrdinaryRadii R:=fun good=>broken.2.2 (lift good)
  rcases finite_or_infinite β with sm|inf
  · let : Finite β:=sm; exact (nr (CellularGenerated.finite R).hasOrdinaryRadii).elim
  let : Infinite β:=inf
  have red:=stop.resolve_left (fun h=>not_infinite_iff_finite.mpr h inf)
  have low:liminf (rootRate (tupleOrbitSeq R β)) atTop≠⊤:=
    ((fac.labelled_lower_le fQ).trans_lt (lt_top_iff_ne_top.mpr broken.2.1)).ne
  obtain ⟨sr,cr⟩:=fac.stable_no_coding fQ f st nc
  refine ⟨β,R,cβ,inf,cl,f,low,nr,red,sr,cr,?_⟩
  by_contra no
  have unary:FiniteCofiniteUnary R:=by
    intro p u ψ
    let W:Set β:={x | ψ.Realize (Sum.elim u (fun _:Fin 1=>x))}
    by_cases finiteW:W.Finite
    · exact Or.inl finiteW
    · exact Or.inr (by by_contra neg; exact no ⟨p,u,ψ,finiteW,neg⟩)
  have sm:=oneGenericOrbit_of_unary R f unary
  obtain ⟨x,y,ne,pair⟩:=pair_witness_of_disintegrated R cl sm (finite_rate_disintegrated R f sm low)
  rcases pair with a|⟨a,b⟩
  · exact ne (red.1 x y a)
  · exact ne (red.2 x y ((finite_stabilizer_orbit_iff R _ _).mp a) ((finite_stabilizer_orbit_iff R _ _).mp b))

#print axioms counterexample_yields_nonminimal_reduced_core
end CanonicalLayers
end KiwiLean.R418
