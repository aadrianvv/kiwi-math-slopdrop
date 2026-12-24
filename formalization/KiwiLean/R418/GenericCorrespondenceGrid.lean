import KiwiLean.R418.TupleCodingGrowth

/-! A group-free finite rectangle argument for the strongly minimal obstruction.
Cofinitely many domain points, finite forward and inverse fibres, and almost-disjoint
rows give actual singleton cells recognized with *both* directions of the formula. -/
namespace KiwiLean.R418
open Filter Finset
variable {A B C α : Type*}

private theorem many_disjoint_columns [Infinite B] (bad : Finset B) (v : B→Finset C)
    (back : ∀z:C,{y | z∈v y}.Finite) (m:ℕ) :
    ∃S:Finset B,S.card=m ∧ (∀y∈S,y∉bad) ∧ ∀x∈S,∀y∈S,x≠y→Disjoint (v x) (v y) := by
  classical
  induction m with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨S,card,ok,apart⟩ := ih
    let used := S.biUnion v
    let avoid := used.biUnion (fun z=>(back z).toFinset)
    obtain ⟨t,off⟩ := ((bad∪S∪avoid).finite_toSet.infinite_compl).nonempty
    have bt : t∉bad := fun h=>off (mem_union_left _ (mem_union_left _ h))
    have st : t∉S := fun h=>off (mem_union_left _ (mem_union_right _ h))
    have fresh (x:B) (hx:x∈S) : Disjoint (v t) (v x) := by
      apply disjoint_left.mpr
      intro z ht hz
      exact off (mem_union_right _ (mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨x,hx,hz⟩,(back z).mem_toFinset.mpr ht⟩))
    refine ⟨insert t S,(card_insert_of_notMem st).trans (congrArg (·+1) card),?_,?_⟩
    · intro x hx; rcases mem_insert.mp hx with rfl|hs; exact bt; exact ok x hs
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|hs <;> rcases mem_insert.mp hy with rfl|hs'
      · exact (ne rfl).elim
      · exact fresh _ hs'
      · exact (fresh _ hs).symm
      · exact apart x hs y hs' ne

/-- From a concrete family of almost-disjoint finite-valued generic correspondences,
produce one simultaneous honest m×m array, not merely many distinct output values. -/
theorem generic_ternary_rectangle [Infinite B] (R:A→B→C→Prop) (m:ℕ) (rows:Fin m→A)
    (domain : ∀i,{y | ¬∃z,R (rows i) y z}.Finite)
    (forward : ∀i y,{z | R (rows i) y z}.Finite)
    (backward : ∀i z,{y | R (rows i) y z}.Finite)
    (apart : ∀i j,i≠j→{y | ∃z,R (rows i) y z ∧ R (rows j) y z}.Finite) :
    ∃(b:Fin m→B) (out:Fin m×Fin m→C), ∀i j uv,R (rows i) (b j) (out uv) ↔ uv=(i,j) := by
  classical
  let dom := univ.biUnion (fun i=>(domain i).toFinset)
  let overlap (ij:Fin m×Fin m) : Finset B := if ne : ij.1≠ij.2 then (apart ij.1 ij.2 ne).toFinset else ∅
  let bad := dom∪univ.biUnion overlap
  let v (y:B) := univ.biUnion (fun i=>(forward i y).toFinset)
  have into (i:Fin m) {y z} (h:R (rows i) y z) : z∈v y := mem_biUnion.mpr ⟨i,mem_univ _,(forward i y).mem_toFinset.mpr h⟩
  have back (z:C) : {y | z∈v y}.Finite := by
    let forbidden := univ.biUnion (fun i=>(backward i z).toFinset)
    apply forbidden.finite_toSet.subset
    intro y hy
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,(backward i z).mem_toFinset.mpr ((forward i y).mem_toFinset.mp hit)⟩
  obtain ⟨S,sz,good,free⟩ := many_disjoint_columns bad v back m
  let e : Fin m≃S := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  let b (i:Fin m) := (e i).val
  have ib : Function.Injective b := fun _ _ h=>e.injective (Subtype.ext h)
  have domOK (i j:Fin m) : ∃z,R (rows i) (b j) z := by
    by_contra no
    exact good (b j) (e j).property (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,(domain i).mem_toFinset.mpr no⟩))
  choose out hits using domOK
  refine ⟨b,Function.uncurry out,?_⟩
  intro i j uv; rcases uv with ⟨u,t⟩
  constructor
  · intro test
    have col : j=t := by
      by_contra ne
      exact disjoint_left.mp (free (b j) (e j).property (b t) (e t).property (fun h=>ne (ib h))) (into i test) (into u (hits u t))
    subst t
    have row : i=u := by
      by_contra ne
      have coll : b j∈overlap (i,u) := by simp only [overlap,dite_eq_left ne,Set.Finite.mem_toFinset]; exact ⟨out u j,test,hits u j⟩
      exact good (b j) (e j).property (mem_union_right _ (mem_biUnion.mpr ⟨(i,u),mem_univ _,coll⟩))
    exact Prod.ext row.symm rfl
  · rintro ⟨⟩; exact hits i j

/-- Actual normalized growth obstruction once one fixed first-order formula recognizes
an almost-disjoint family of generic finite correspondences for every finite row count. -/
theorem generic_correspondence_implies_top [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) {p a b:ℕ} (φ : (actionLanguage G).Formula (GridVariables p a b))
    (params:Fin p→α) (L:A→Fin a→α) (U:B→Fin b→α) (includeCell:C→α) [Infinite B]
    (R:A→B→C→Prop) (recognizes : ∀x y z,φ.Realize (gridTuple params (L x) (U y) (includeCell z)) ↔ R x y z)
    (can : ∀m,∃r:Fin m→A,(∀i,{y | ¬∃z,R (r i) y z}.Finite) ∧
       (∀i y,{z | R (r i) y z}.Finite) ∧ (∀i z,{y | R (r i) y z}.Finite) ∧
       (∀i j,i≠j→{y | ∃z,R (r i) y z ∧ R (r j) y z}.Finite)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  apply formula_grids_liminf_top G oligo φ
  intro m
  obtain ⟨r,d,f,bk,ap⟩ := can m
  obtain ⟨s,o,dets⟩ := generic_ternary_rectangle R m r d f bk ap
  exact ⟨⟨params,L∘r,U∘s,includeCell∘o,fun i j t=>(recognizes _ _ _).trans (dets i j t)⟩⟩

#print axioms generic_ternary_rectangle
#print axioms generic_correspondence_implies_top
end KiwiLean.R418
