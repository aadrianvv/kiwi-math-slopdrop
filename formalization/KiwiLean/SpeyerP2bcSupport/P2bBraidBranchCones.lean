module

public import KiwiLean.SpeyerP2bcSupport.P2bBoxedRootClearing

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {V : Type*} [DecidableEq V]

def RootArrow.reverse (a : RootArrow V) : RootArrow V :=
  ⟨a.tail,a.head,Ne.symm a.distinct⟩

theorem RootArrow.reverse_coords (a : RootArrow V) :
    a.reverse.coords = -a.coords := by
  rw [coords_sub,coords_sub,neg_sub]
  rfl

variable {n : ℕ}

def descendingArrow (s : Equiv.Perm (Fin (n+1))) (i : Fin n) : RootArrow (Fin (n+1)) :=
  (braidArrow s i).reverse

theorem descending_negative_normal (s t : Equiv.Perm (Fin (n+1))) (h : s≠t)
    (C : AddSubmonoid (Fin (n+1) → ℤ))
    (ht : ∀ i, (descendingArrow t i).coords ∈ C) :
    ∃ i, -(descendingArrow s i).coords ∈ C := by
  let f : (Fin (n+1) → ℤ) →+ (Fin (n+1) → ℤ) := { toFun := Neg.neg, map_zero' := neg_zero, map_add' := neg_add }
  let D := C.comap f
  have H i : (braidArrow t i).coords ∈ D := by
    change -(braidArrow t i).coords ∈ C
    simpa only [descendingArrow,RootArrow.reverse_coords] using ht i
  obtain ⟨i,hi⟩ := chamber_negative_normal_of_different s t h D H
  refine ⟨i,?_⟩
  change -(-(braidArrow s i).coords) ∈ C at hi
  simpa only [descendingArrow,RootArrow.reverse_coords] using hi

theorem rootCone_duplicate {I : Type*} [Fintype I] (a : I → RootArrow (Fin (n+1))) :
    rootConeAddSubmonoid (Sum.elim a a) = rootConeAddSubmonoid a := by
  ext q
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨fun i=>c (.inl i)+c (.inr i),fun i=>add_nonneg (hc _) (hc _),?_⟩
    intro e
    simpa only [add_mul,Finset.sum_add_distrib,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using h e
  · rintro ⟨c,hc,h⟩
    refine ⟨Sum.elim c 0,?_ ,?_⟩
    · intro i; cases i with
      | inl i => exact hc i
      | inr i => exact le_rfl
    · intro e
      simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
        zero_mul,Finset.sum_const_zero,add_zero,h]

theorem descending_pair_killed (s t : Equiv.Perm (Fin (n+1))) (h : s≠t)
    (A : List (Fin (n+1)→ℤ)) (hr : ∀ i, (descendingArrow s i).coords ∈ A) :
    latticeDifferences A (latticeIndicator
      (↑(rootConeAddSubmonoid (Sum.elim (descendingArrow s) (descendingArrow t))) :
        Set (Fin (n+1) → ℤ))) = 0 := by
  let a := Sum.elim (descendingArrow s) (descendingArrow t)
  let C := rootConeAddSubmonoid a
  obtain ⟨i,hi⟩ := descending_negative_normal s t h C
    (fun j => rootCone_contains_arrow a (Sum.inr j))
  exact latticeDifferences_kill_if_mem (C:=C) A (hr i)
    (rootCone_contains_arrow a (Sum.inl i)) hi

theorem descending_leaf_pivot (s : Equiv.Perm (Fin (n+1))) :
    LeafPivot (fun i=>(descendingArrow s i).coords) := by
  intro S hs
  obtain ⟨i,hi,e,h,off⟩ := braid_arrow_leaf_pivot s S hs
  refine ⟨i,hi,e,?_ ,?_⟩
  · rcases h with h|h
    · exact Or.inr (by simp [descendingArrow,RootArrow.reverse_coords,h])
    · exact Or.inl (by simp [descendingArrow,RootArrow.reverse_coords,h])
  · intro j hj
    simp [descendingArrow,RootArrow.reverse_coords, off j hj]

theorem normalList_sum_elim_perm {I J : Type*} [Fintype I] [Fintype J]
    (a : I → RootArrow (Fin (n+1))) (b : J → RootArrow (Fin (n+1))) :
    (normalList (Sum.elim a b)).Perm (normalList a ++ normalList b) := by
  classical
  let L : List (I⊕J) := Finset.univ.toList
  let A : List (I⊕J) := (Finset.univ : Finset I).toList.map Sum.inl
  let B : List (I⊕J) := (Finset.univ : Finset J).toList.map Sum.inr
  have H : L.Perm (A++B) := List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    (List.nodup_append.mpr ⟨(Finset.nodup_toList _).map Sum.inl_injective,
      (Finset.nodup_toList _).map Sum.inr_injective,?_⟩) |>.mpr (fun i => by
        cases i <;> simp)
  · simpa only [normalList,L,A,B,List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr] using
      H.map (fun i=>(Sum.elim a b i).coords)
  · intro i hi j hj
    obtain ⟨i',_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨j',_,rfl⟩ := List.mem_map.mp hj
    exact Sum.inl_ne_inr

theorem descending_pair_cleared_normal (s t : Equiv.Perm (Fin (n+1))) :
    latticeDifferences (normalList (Sum.elim (descendingArrow s) (descendingArrow t)))
      (latticeIndicator (↑(rootConeAddSubmonoid (Sum.elim (descendingArrow s) (descendingArrow t))) :
        Set (Fin (n+1) → ℤ))) =
    if s=t then (chamberDenom (normalList (descendingArrow s))).coeff else 0 := by
  by_cases h : s=t
  · subst t
    rw [ite_eq_left rfl,latticeDifferences_perm (normalList_sum_elim_perm _ _),
      rootCone_duplicate,latticeDifferences_append,normalList_clears_rootCone _ (descending_leaf_pivot s),
      latticeDifferences_delta]
  · rw [ite_eq_right h]
    apply descending_pair_killed s t h
    intro i
    exact List.mem_map.mpr ⟨Sum.inl i,by simp,rfl⟩

#print axioms descending_pair_killed
#print axioms rootCone_duplicate
#print axioms descending_pair_cleared_normal
end KiwiLean.Speyer.Structure.Cells
