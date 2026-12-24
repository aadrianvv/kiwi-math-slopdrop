import KiwiLean.R418.CanonicalReducedCore
import KiwiLean.R418.DefinableFactorTransfer
import KiwiLean.R418.StableQuotientReduction
import KiwiLean.R418.OrdinaryRadiiLabelled
import KiwiLean.R418.OrdinaryRadiusSetEndpoint

/-! No hereditary cellular classification, predefined spatial partition, or numerical
bound appears in the sole remaining group-theoretic sufficient condition: one pair of
distinct points which can be interchanged alone or are mutually algebraic in any
countably categorical stable noncoding theory. The finite-rank canonical descent and
all weighted-series and concrete Cameron transfers are provided in this development.
This does not assert that every such theory has the required pair. -/
namespace KiwiLean.R418
open Filter FirstOrder
open scoped NNReal ENNReal Topology FirstOrder
universe u
namespace CanonicalLayers
open IntrinsicAlgebraicity

/-- A nonrecursive, local two-point conclusion for a full first-order automorphism
group. In the second alternative the two actual point stabilizer orbits must be finite.
No hierarchy, orbit series, or decomposition is part of the structural assertion. -/
def StableNoCodingPointPair : Prop :=
  ∀ (L:Language.{0,u}) [L.IsRelational] [Countable L.Symbols] (β:Type u)
    [L.Structure β] [Countable β] [Infinite β] (Q:Subgroup (_root_.Equiv.Perm β)),
    Cardinal.aleph0.{u}.Categorical (L.completeTheory β) →
    (∀g : _root_.Equiv.Perm β,g∈Q ↔ ∃e:β ≃[L] β,e.toEquiv=g) →
    TheoryStableByOrder L (L.completeTheory β) → ¬TheoryHasCoding L (L.completeTheory β) →
    ∃x y:β,x≠y ∧ (SwapPair Q x y ∨ ((fixedOrbit Q x y).Finite ∧ (fixedOrbit Q y x).Finite))

theorem ordinary_radii_of_point_pair_principle {α:Type u} [Countable α] [Infinite α]
    (pointPair:StableNoCodingPointPair.{u}) (G:Subgroup (Equiv.Perm α)) (closed:finiteAgreementClosure G=G)
    (oligo:∀n,Finite (TupleOrbits G α n)) (stable:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (nocode:¬TheoryHasCoding (actionLanguage G) ((actionLanguage G).completeTheory α)) : HasOrdinaryRadii G := by
  classical
  obtain ⟨β,Q,count,closedQ,fin,finalGroup,_,factor,transfer⟩:=exists_canonical_reduced_factor G closed oligo
  apply transfer
  rcases finite_or_infinite β with f|inf
  · let : Finite β:=f
    exact (CellularGenerated.finite Q).hasOrdinaryRadii
  let : Countable β:=count
  let : Infinite β:=inf
  have reduced:= finalGroup.resolve_left (fun f=>not_infinite_iff_finite.mpr f inf)
  let L:=actionLanguage Q
  let : L.IsRelational:=fun _=>inferInstanceAs (IsEmpty Empty)
  let : ∀n,Finite (L.Relations n):=fun n=>finite_assignment_orbits Q (Fin n) (fin _)
  let : Countable L.Symbols:=by
    change Countable ((Σ n:ℕ,Empty) ⊕ (Σ n:ℕ,L.Relations n)); infer_instance
  have aut (g:_root_.Equiv.Perm β):g∈Q↔∃e:β ≃[L] β,e.toEquiv=g:=by
    simpa only [closedQ] using closure_iff_canonical_automorphism Q g
  obtain ⟨stableQ,codeQ⟩:=factor.stable_no_coding oligo fin stable nocode
  obtain ⟨x,y,ne,pair⟩:=pointPair L β Q (canonical_countable_categoricity Q fin) aut stableQ codeQ
  exfalso
  rcases pair with sv|⟨a,b⟩
  · exact ne (reduced.1 x y sv)
  · exact ne (reduced.2 x y ((finite_stabilizer_orbit_iff Q x y).mp a) ((finite_stabilizer_orbit_iff Q y x).mp b))

/-- The two original publication ranges and arbitrary original infinite degree, with
only the local point-pair recognition principle left to prove. -/
theorem cameron_limits_of_point_pair_principle {α:Type u} [Infinite α] [DecidableEq α]
    (pointPair:StableNoCodingPointPair.{u}) (G:Subgroup (Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) :
    (∃A:ℝ≥0∞,Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) := by
  classical
  obtain ⟨D,count,inf,K,fin,counts⟩:=countable_model_orbit_counts G oligo
  let : Countable D:=count.to_subtype; let : Infinite D:=inf.to_subtype
  have L:tupleOrbitSeq K D=tupleOrbitSeq G α:=funext (fun n=>by simp only [tupleOrbitSeq,(counts n).1])
  have U:setOrbitSeq K D=setOrbitSeq G α:=funext (fun n=>by simp only [setOrbitSeq,(counts n).2])
  rw [←L,←U]
  let β:=GenuineComponents K ℚ
  let Q:=finiteAgreementClosure (componentAction K ℚ).range
  let : Countable β:=Quotient.countable
  have contain:(componentAction K ℚ).range≤Q:=le_finiteAgreementClosure _
  have qfin (n):Finite (TupleOrbits Q β n):=by
    let : Finite (TupleOrbits K D n):=fin n
    let e:=(component_tuple_orbits_embed K ℚ Q contain n).some
    exact Finite.of_injective e e.injective
  have radii (i:Infinite β) (f:liminf (rootRate (tupleOrbitSeq Q β)) atTop≠⊤):HasOrdinaryRadii Q:=by
    let : Infinite β:=i
    obtain ⟨st,nc⟩:=genuine_quotient_theory_stable_no_coding K fin Q contain f
    exact ordinary_radii_of_point_pair_principle pointPair Q (finiteAgreementClosure_idempotent _) qfin st nc
  refine ⟨⟨_,labelled_limit_from_quotient_classification K fin (fun i _ f=>(entire_tuple_of_ordinary_radii (radii i f)).2)⟩,
    ⟨_,actual_set_liminf_one_le K ?_,unlabelled_limit_from_quotient_radii K fin radii⟩⟩
  intro n
  let : Finite (TupleOrbits K D n):=fin n
  exact set_orbits_finite_of_tuple_orbits n

#print axioms ordinary_radii_of_point_pair_principle
#print axioms cameron_limits_of_point_pair_principle
end CanonicalLayers
end KiwiLean.R418
