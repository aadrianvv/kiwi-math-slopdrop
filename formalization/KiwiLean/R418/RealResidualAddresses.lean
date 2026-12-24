import KiwiLean.R418.CanonicalSetAnchor
import KiwiLean.R418.FiniteRelationalResidual

/-! Any actual Cameron counterexample would require a two-point irreducible
finite-signature symmetry action in which *every* infinite finitely named invariant
region contains a real indiscernible family with a genuinely outside real that
addresses exactly one of its members across arbitrary finite tuple tests. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter StronglyMinimalAction FirstOrder
open scoped NNReal ENNReal FirstOrder
universe u

def AnchoredRegion {α:Type u} [DecidableEq α] (G:Subgroup (_root_.Equiv.Perm α)) (D:Finset α) (W:Set α):Prop:=
  ∃ A:Set α, A.Infinite ∧ A⊆W ∧ SetIndiscernible G A D ∧
    ∃y∉A, (¬SetIndiscernible G A (insert y D)) ∧ ∃!a:A,DeleteRestores G A (insert y D) a

theorem every_infinite_region_has_real_address {α:Type u} [Countable α] [Infinite α] [DecidableEq α]
    (G:Subgroup (_root_.Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) (closed:finiteAgreementClosure G=G)
    (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (st:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (twin:∀x y:α, SwapPair G x y→x=y) (D:Finset α) (W:Set α) (large:W.Infinite)
    (inv:∀g:G,Fixes G D g→∀x,x∈W↔g.val x∈W):AnchoredRegion G D W := by
  classical
  obtain ⟨I,inside,ind⟩:=exists_set_inside_stable_region G oligo low st D W large inv
  let A:=Set.range I
  have huge:A.Infinite:=Set.infinite_range_of_injective I.injective
  let : Infinite A:=huge.to_subtype
  have mono {D E:Finset α} (de:D⊆E) (h:SetIndiscernible G A E):SetIndiscernible G A D:=fun n p q=>(h n p q).mono de
  obtain ⟨y,ext,bad⟩:=external_point_of_twin_free G A oligo low closed twin (mono (empty_subset _) ind)
  have miss:¬SetIndiscernible G A (insert y D):=fun h=>bad (mono (singleton_subset_iff.mpr (mem_insert_self _ _)) h)
  exact ⟨A,huge,fun _ ⟨i,e⟩=>e ▸ inside i,ind,y,ext,miss,unique_anchor_of_breaking G oligo low st A D ind y miss⟩

theorem counterexample_requires_ubiquitous_real_addresses {α:Type u} [Infinite α] [DecidableEq α]
    (G:Subgroup (_root_.Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) (fails:¬CameronRanges G):
    ∃(β:Type u) (R:Subgroup (_root_.Equiv.Perm β)) (L:Language.{0,u}) (s:L.Structure β) (d:DecidableEq β),letI:=s; letI:=d;
      Countable β ∧ Infinite β ∧ Finite L.Symbols ∧ L.IsRelational ∧
      (∀g : _root_.Equiv.Perm β,g∈R ↔ ∃e:β ≃[L] β,e.toEquiv=g) ∧
      Reduced R ∧ ¬FiniteCofiniteUnary R ∧
      ∀(D:Finset β) (W:Set β),W.Infinite→(∀g:R,Fixes R D g→∀x,x∈W↔g.val x∈W)→AnchoredRegion R D W := by
  classical
  obtain ⟨β,R,L,s,count,inf,finite,rel,aut,cl,fin,red,low,st,_,nonmin⟩:=counterexample_yields_finite_relational_symmetry G oligo fails
  let : Countable β:=count; let : Infinite β:=inf; let : L.Structure β:=s
  exact ⟨β,R,L,s,Classical.decEq β,count,inf,finite,rel,aut,red,nonmin,every_infinite_region_has_real_address R fin cl low st red.1⟩

#print axioms every_infinite_region_has_real_address
#print axioms counterexample_requires_ubiquitous_real_addresses
end KiwiLean.R418.CanonicalLayers
