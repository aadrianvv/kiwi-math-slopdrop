import KiwiLean.R418.GenericTransportSwaps
import KiwiLean.R418.StronglyMinimalOrbitGeometry
import KiwiLean.R418.PointPairWitness

/-! In a strongly minimal action with disintegrated transitively algebraic closure, a
reduced infinite factor is impossible. The exchange of finite singleton stabilizer
orbits is a theorem; the actual transposition follows by two real group transports. -/
namespace KiwiLean.R418
open Finset CanonicalLayers IntrinsicAlgebraicity
universe u
namespace StronglyMinimalAction
variable {α:Type u} [DecidableEq α]

omit [DecidableEq α] in
theorem singleton_over (G:Subgroup (Equiv.Perm α)) (a b:α) :
    over G {a} b=fixedOrbit G a b := by
  ext z
  constructor
  · rintro ⟨g,fg,eq⟩; exact ⟨g,fg _ (mem_singleton_self _),eq⟩
  · rintro ⟨g,fa,eq⟩; exact ⟨g,fun x hx=>mem_singleton.mp hx ▸ fa,eq⟩

/-- Sufficient (and genuinely weaker than demand for a supplied decomposition):
only algebraic dependencies over finite sets must come from a singleton or from ∅. -/
theorem pair_witness_of_disintegrated [Infinite α] (G:Subgroup (Equiv.Perm α)) (closed:finiteAgreementClosure G=G)
    (sm:OneGenericOrbit G)
    (span:∀D:Finset α,∀z:α,Alg G D z → Alg G ∅ z ∨ ∃a∈D,Alg G {a} z) :
    ∃x y:α,x≠y ∧ (SwapPair G x y ∨ ((fixedOrbit G x y).Finite ∧ (fixedOrbit G y x).Finite)) := by
  classical
  by_cases pair:∃x y:α,x≠y ∧ (fixedOrbit G x y).Finite ∧ (fixedOrbit G y x).Finite
  · obtain ⟨x,y,ne,a,b⟩:=pair; exact ⟨x,y,ne,Or.inr ⟨a,b⟩⟩
  let base:=finite_algebraic_closure G sm ∅
  let B:=base.toFinset
  have gen (D:Finset α) (z:α) (zd:z∉D) (zb:z∉B):¬Alg G D z := by
    intro h
    have zf:¬Alg G ∅ z:=fun k=>zb (base.mem_toFinset.mpr k)
    obtain empty|⟨a,ad,haz⟩:=span D z h
    · exact zf empty
    have hza:Alg G {z} a:=by
      have ex:=alg_exchange G sm ∅ a z zf (by simpa only [Finset.insert_empty] using haz)
      simpa only [Finset.insert_empty] using ex
    have c: (fixedOrbit G a z).Finite:=by rw [←singleton_over]; exact haz
    have d: (fixedOrbit G z a).Finite:=by rw [←singleton_over]; exact hza
    exact pair ⟨a,z,fun e=>zd (e ▸ ad),c,d⟩
  obtain ⟨x,xb⟩:=B.finite_toSet.infinite_compl.nonempty
  obtain ⟨y,yb⟩:=(insert x B).finite_toSet.infinite_compl.nonempty
  have ne:x≠y:=fun e=>yb (e ▸ mem_insert_self _ _)
  have yf:y∉B:=fun h=>yb (mem_insert_of_mem h)
  refine ⟨x,y,ne,Or.inl ((swap_pair_iff G x y).mpr ?_)⟩
  exact point_swap_of_generic_transports G closed B
    (fun D a ad ab b bd bb=>generic_pair_match G sm (gen D a ad ab) (gen D b bd bb)) xb yf

#print axioms pair_witness_of_disintegrated
end StronglyMinimalAction
end KiwiLean.R418
