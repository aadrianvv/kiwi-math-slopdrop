import KiwiLean.R418.NormalizedOrbitBounds
import Mathlib.Data.Fintype.Perm

/-! Passing from finite unlabelled lower rate to finite *normalised*
labelled lower rate. The choice of an ordering for each representative
set is not required to commute with the action. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal
variable {α G : Type*} [Group G] [MulAction G α] [DecidableEq α]

private def forgetTupleOrbit (n : ℕ) : TupleOrbits G α n → SetOrbits G α n :=
  Quotient.map (Set.powersetCard.mulActionHom_of_embedding G α n) (by
    intro x y he
    obtain ⟨g,hg⟩ := he
    exact ⟨g,(map_smul (Set.powersetCard.mulActionHom_of_embedding G α n) g y).symm.trans
      (congrArg (Set.powersetCard.mulActionHom_of_embedding G α n) hg)⟩)

theorem set_orbits_finite_of_tuple_orbits (n : ℕ) [Finite (TupleOrbits G α n)] : Finite (SetOrbits G α n) := by
  apply Finite.of_surjective (forgetTupleOrbit (G:=G) (α:=α) n)
  intro q
  induction q using Quotient.inductionOn with
  | _ s =>
    obtain ⟨t,ht⟩ := Set.powersetCard.mulActionHom_of_embedding_surjective G α s
    exact ⟨Quotient.mk _ t,congrArg (Quotient.mk _) ht⟩

/-- Each n-set orbit has at most n! distinct orderings up to the
original permutation action, including n=0. -/
theorem tuple_orbits_le_set_orbits_mul_factorial (n : ℕ) [Finite (SetOrbits G α n)] :
    Nat.card (TupleOrbits G α n) ≤ Nat.card (SetOrbits G α n)*n.factorial := by
  classical
  let S := SetOrbits G α n
  let A := Set.powersetCard.mulActionHom_of_embedding G α n
  choose enum en using fun q : S => Set.powersetCard.mulActionHom_of_embedding_surjective G α q.out
  let send (p : S × Equiv.Perm (Fin n)) : TupleOrbits G α n := Quotient.mk _ (p.2.toEmbedding.trans (enum p.1))
  have onto : Function.Surjective send := by
    intro o
    induction o using Quotient.inductionOn with
    | _ v =>
      let q : S := Quotient.mk _ (A v)
      obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk _ q.out=Quotient.mk (MulAction.orbitRel G _) (A v) from q.out_eq)
      let u := g • v
      have eu : A u=q.out := (map_smul A g v).trans hg
      have eu' : Set.powersetCard.ofFinEmb n α (enum q)=Set.powersetCard.ofFinEmb n α u := (en q).trans eu.symm
      have supports : Set.range (enum q)=Set.range u := by
        rw [←Set.powersetCard.coe_ofFinEmb n α (enum q),←Set.powersetCard.coe_ofFinEmb n α u,eu']
      have find (i : Fin n) : u i ∈ Set.range (enum q) := supports.symm ▸ (Set.mem_range_self i)
      choose h hh using find
      have inj : Function.Injective h := by
        intro i j eq
        exact u.injective ((hh i).symm.trans ((congrArg (enum q) eq).trans (hh j)))
      let σ := Equiv.ofBijective h ⟨inj,Finite.surjective_of_injective inj⟩
      have identify : σ.toEmbedding.trans (enum q)=u := Function.Embedding.ext hh
      refine ⟨(q,σ),?_⟩
      change Quotient.mk (MulAction.orbitRel G _) (σ.toEmbedding.trans (enum q))=Quotient.mk _ v
      rw [identify]
      exact Quotient.sound ⟨g,rfl⟩
  have h := Nat.card_le_card_of_surjective send onto
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin n)),Fintype.card_perm,Fintype.card_fin] using h

/-- Applies to every oligomorphic action, irrespective of faithfulness,
transitivity, or the ambient cardinality. -/
theorem labelled_liminf_le_unlabelled_liminf (oligo : ∀n,Finite (TupleOrbits G α n)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop ≤ liminf (rootRate (setOrbitSeq G α)) atTop := by
  apply liminf_le_liminf (Eventually.of_forall ?_)
  intro n
  let : Finite (TupleOrbits G α n) := oligo n
  let : Finite (SetOrbits G α n) := set_orbits_finite_of_tuple_orbits n
  apply ENNReal.coe_le_coe.mpr
  apply NNReal.rpow_le_rpow _ (by positivity)
  change (Nat.card (TupleOrbits G α n):ℝ≥0)/(n.factorial:ℝ≥0) ≤ Nat.card (SetOrbits G α n)
  apply (div_le_iff₀ (show (0:ℝ≥0)<n.factorial by exact_mod_cast n.factorial_pos)).mpr
  exact_mod_cast tuple_orbits_le_set_orbits_mul_factorial (G:=G) (α:=α) n

#print axioms set_orbits_finite_of_tuple_orbits
#print axioms tuple_orbits_le_set_orbits_mul_factorial
#print axioms labelled_liminf_le_unlabelled_liminf
end KiwiLean.R418
