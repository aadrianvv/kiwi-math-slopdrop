module

public import KiwiLean.SpeyerP2bcSupport.P2bBoxedRootChamber

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open scoped Classical BigOperators

variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def normalList (a : I → RootArrow (Fin (n+1))) : List (Fin (n+1) → ℤ) :=
  Finset.univ.toList.map (fun i => (a i).coords)

theorem normalList_subsets_perm (a : I → RootArrow (Fin (n+1))) (J : Finset I) :
    (normalList a).Perm
      (normalList (fun i : (Jᶜ : Finset I) => a i) ++ normalList (fun i : J => a i)) := by
  classical
  let L : List I := Finset.univ.toList
  let A : List I := (Finset.univ : Finset J).toList.map Subtype.val
  let B : List I := (Finset.univ : Finset (Jᶜ : Finset I)).toList.map Subtype.val
  have LA : ∀ i, i ∈ A ↔ i ∈ J := by
    intro i
    change i ∈ (Finset.univ : Finset J).toList.map Subtype.val ↔ _
    simp
  have LB : ∀ i, i ∈ B ↔ i ∉ J := by
    intro i
    change i ∈ (Finset.univ : Finset (Jᶜ : Finset I)).toList.map Subtype.val ↔ _
    simp
  have hA : A.Nodup := (Finset.nodup_toList _).map Subtype.val_injective
  have hB : B.Nodup := (Finset.nodup_toList _).map Subtype.val_injective
  have hD : List.Disjoint B A := fun _ h h' => (LB _).mp h ((LA _).mp h')
  have H : L.Perm (B++A) := List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
    (List.nodup_append.mpr ⟨hB,hA,fun i hi j hj eq=>hD hi (eq.symm ▸ hj)⟩) |>.mpr (fun i => by
      simp [List.mem_append,LA,LB]; exact em (i ∈ J) |>.symm)
  simpa only [normalList,L,A,B,List.map_append,List.map_map,Function.comp_def] using
    H.map (fun i=>(a i).coords)

theorem normalList_clears_rootCone (a : I → RootArrow (Fin (n+1)))
    (ha : LeafPivot (fun i => (a i).coords)) :
    latticeDifferences (normalList a)
      (latticeIndicator (↑(rootConeAddSubmonoid a) : Set (Fin (n+1)→ℤ))) = latticeDelta := by
  exact forest_real_cone_clears (fun i => (a i).coords) ha Finset.univ.toList
    (Finset.nodup_toList _) (Finset.toList_toFinset _)

noncomputable def rootChamberFace (a : I → RootArrow (Fin (n+1))) (J : Finset I)
    (hl : LeafPivot (fun i : J => (a i).coords)) (w : ℤ) :
    ChamberFaceData (Fin (n+1) → ℤ) where
  active := normalList (fun i : J => a i)
  inactive := normalList (fun i : (Jᶜ : Finset I) => a i)
  normal := latticeIndicator (↑(rootConeAddSubmonoid (fun i : J => a i)) : Set (Fin (n+1)→ℤ))
  weight := w
  clear := normalList_clears_rootCone (fun i : J => a i) hl

theorem boxed_root_conditional_clearing (a : I → RootArrow (Fin (n+1))) (b : I → ℝ)
    (full : ∀ d : RealZeroSum n, (∀ i, dotPair (a i).realRoot d = 0) → d=0)
    (nonempty : ∃ z, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z)
    (leaf : ∀ z, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z →
      LeafPivot (fun i : activeConstraints (fun i=>dotPair (a i).realRoot) b z => (a i).coords))
    {X : Type*} [Fintype X] (p : X → RealZeroSum n) (w : X → ℤ)
    (hp : ∀ x, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b (p x))
    (mass : ∀ J : Finset I, (∃ z, HalfspaceFeasible (fun i=>dotPair (a i).realRoot) b z ∧
      J ⊆ activeConstraints (fun i=>dotPair (a i).realRoot) b z) →
      (∑ x, if J ⊆ activeConstraints (fun i=>dotPair (a i).realRoot) b (p x) then w x else 0)=1) :
    let F (x : X) := rootChamberFace a
      (activeConstraints (fun i=>dotPair (a i).realRoot) b (p x)) (leaf _ (hp x)) (w x)
    (∑ x, (F x).weight • chamberDenom (F x).inactive).coeff =
      latticeDifferences (normalList a)
        (latticeIndicator (↑(rootConeAddSubmonoid a) : Set (Fin (n+1)→ℤ))) := by
  intro F
  apply chamber_clear_face_sum
  · intro x
    exact normalList_subsets_perm a _
  · exact boxed_root_cone_euler a b full nonempty leaf p w hp mass

#print axioms boxed_root_conditional_clearing
end KiwiLean.Speyer.Structure.Cells
