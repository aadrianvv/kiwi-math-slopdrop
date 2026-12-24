import KiwiLean.R418.BoundedOrbitReduct
import KiwiLean.R418.CounterexampleResidual

/-! Any true failure of Cameron's unrestricted limits would already force an
infinite, two-point irreducible stable noncoding *finite relational presentation*.
The larger finite-signature symmetry group is allowed to recover ordinary radii;
what is preserved here is precisely the obstruction to every genuine point pair. -/
namespace KiwiLean.R418.CanonicalLayers
open FirstOrder Filter IntrinsicAlgebraicity StronglyMinimalAction
open scoped NNReal ENNReal FirstOrder
universe u

private theorem alg_of_group_le {β:Type u} {G H:Subgroup (_root_.Equiv.Perm β)}
    (inc:G≤H) {x y:β} (h:Algebraic H x y):Algebraic G x y := by
  obtain ⟨R,mem⟩:=h
  exact ⟨⟨R.row,fun g a b=>R.invariant ⟨g.val,inc g.property⟩ a b⟩,mem⟩

/-- An entirely unconditional exclusion principle: a counterexample needs an actual
finite relational symmetry group on countably many points, with no twins, no
mutually algebraic distinct pair, and a named canonical unary formula splitting
its domain into two infinite parts. No classification or growth upper hypothesis
is supplied; finite lower growth and logical noncoding are necessary consequences. -/
theorem counterexample_yields_finite_relational_symmetry {α:Type u} [Infinite α] [DecidableEq α]
    (G:Subgroup (_root_.Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) (fails:¬CameronRanges G) :
    ∃ (β:Type u) (R:Subgroup (_root_.Equiv.Perm β)) (L:Language.{0,u}) (s:L.Structure β), letI := s;
      Countable β ∧ Infinite β ∧ Finite L.Symbols ∧ L.IsRelational ∧
      (∀g : _root_.Equiv.Perm β,g∈R ↔ ∃e:β ≃[L] β,e.toEquiv=g) ∧
      finiteAgreementClosure R=R ∧ (∀n,Finite (TupleOrbits R β n)) ∧ Reduced R ∧
      liminf (rootRate (tupleOrbitSeq R β)) atTop≠⊤ ∧
      TheoryStableByOrder (actionLanguage R) ((actionLanguage R).completeTheory β) ∧
      ¬TheoryHasCoding (actionLanguage R) ((actionLanguage R).completeTheory β) ∧
      ¬FiniteCofiniteUnary R := by
  classical
  obtain ⟨β,Q,count,inf,cl,qfin,low,_,red,st,nc,_⟩:=counterexample_yields_nonminimal_reduced_core G oligo fails
  let : Countable β:=count; let : Infinite β:=inf
  obtain ⟨k,same⟩:=exists_swap_detecting_arity Q cl qfin
  let H:=arityClosure Q k
  let inc:Q≤H:=le_arityClosure Q k
  let F:Factor Q H:=⟨id,Subgroup.inclusion inc,Function.surjective_id,fun _ _=>rfl⟩
  have hfin (n):Finite (TupleOrbits H β n):=by
    let : Finite (TupleOrbits Q β n):=qfin n
    let e:=(F.tuple_embedding n).some
    exact Finite.of_injective e e.injective
  have hr:Reduced H:=⟨fun x y h=>red.1 x y ((same x y).mp h),
    fun x y h j=>red.2 x y (alg_of_group_le inc h) (alg_of_group_le inc j)⟩
  have small:liminf (rootRate (tupleOrbitSeq H β)) atTop≠⊤:=
    ((F.labelled_lower_le qfin).trans_lt (lt_top_iff_ne_top.mpr low)).ne
  obtain ⟨hstable,hnc⟩:=F.stable_no_coding qfin hfin st nc
  let L:=boundedLanguage Q k
  refine ⟨β,H,L,inferInstance,count,inf,finite_bounded_symbols Q k qfin,
    (fun _=>inferInstanceAs (IsEmpty Empty)),arityClosure_iff_finite_automorphism Q k,
    arityClosure_closed Q k,hfin,hr,small,hstable,hnc,?_⟩
  intro unary
  have sm:=oneGenericOrbit_of_unary H hfin unary
  obtain ⟨x,y,ne,pair⟩:=pair_witness_of_disintegrated H (arityClosure_closed Q k) sm (finite_rate_disintegrated H hfin sm small)
  rcases pair with h|⟨a,b⟩
  · exact ne (hr.1 x y h)
  · exact ne (hr.2 x y ((finite_stabilizer_orbit_iff H x y).mp a) ((finite_stabilizer_orbit_iff H y x).mp b))

#print axioms counterexample_yields_finite_relational_symmetry
end KiwiLean.R418.CanonicalLayers
