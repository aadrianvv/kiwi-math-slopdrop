import Mathlib.Data.Finset.Powerset

/-! The exact face-set difference for a single circuit exchange.
The only geometric inputs are the common exterior facets and that neither
interior circuit simplex is a face of the exterior. -/
namespace KiwiLean.R420.Wall
set_option autoImplicit false
variable {V : Type*} [DecidableEq V]

def faceOf (F : Finset (Finset V)) (T : Finset V) : Prop :=
  ∃ A∈F, T⊆A

theorem local_circuit_faces (C M : Finset V) (T : Finset V) :
    faceOf (M.image (fun m => C.erase m)) T ↔ T⊆C ∧ ¬M⊆T := by
  constructor
  · rintro ⟨A,hA,hT⟩
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨hT.trans (Finset.erase_subset _ _),fun s =>
      (Finset.notMem_erase _ _) (hT (s hm))⟩
  · rintro ⟨tc,nm⟩
    obtain ⟨m,hm,nt⟩ := Finset.not_subset.mp nm
    exact ⟨C.erase m,Finset.mem_image_of_mem _ hm,
      fun i hi => Finset.mem_erase.mpr ⟨fun e => nt (e ▸ hi),tc hi⟩⟩

theorem exterior_union (O F : Finset (Finset V)) (T : Finset V) :
    faceOf (O∪F) T ↔ faceOf O T ∨ faceOf F T := by
  classical
  simp only [faceOf, Finset.mem_union, or_and_right, exists_or]

theorem circuit_face_difference {C D M : Finset V}
    (cup : D∪M=C)
    (O : Finset (Finset V))
    (noD : ¬faceOf O D) (noM : ¬faceOf O M)
    (G H : Finset (Finset V))
    (g : ∀ T, T ∈ G ↔ faceOf (O∪M.image (fun m => C.erase m)) T)
    (h : ∀ T, T ∈ H ↔ faceOf (O∪D.image (fun m => C.erase m)) T) :
    G\H = (C.powerset.filter (fun T => D⊆T)).erase C ∧
    H\G = (C.powerset.filter (fun T => M⊆T)).erase C := by
  have Dc : D⊆C := cup ▸ Finset.subset_union_left
  have Mc : M⊆C := cup ▸ Finset.subset_union_right
  have both (T : Finset V) : C⊆T ↔ D⊆T ∧ M⊆T := by rw [← cup,Finset.union_subset_iff]
  have negD {T : Finset V} (td : D⊆T) : ¬faceOf O T := by
    rintro ⟨A,hA,ta⟩
    exact noD ⟨A,hA,td.trans ta⟩
  have negM {T : Finset V} (tm : M⊆T) : ¬faceOf O T := by
    rintro ⟨A,hA,ta⟩
    exact noM ⟨A,hA,tm.trans ta⟩
  constructor
  · ext T
    rw [Finset.mem_sdiff,g,h,exterior_union,exterior_union,
      local_circuit_faces _ _ _,local_circuit_faces _ _ _,
      Finset.mem_erase,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨g,nh⟩
      have nO : ¬faceOf O T := fun o => nh (Or.inl o)
      obtain ⟨tc,nm⟩ := g.resolve_left nO
      have td : D⊆T := by
        by_contra nd
        exact nh (Or.inr ⟨tc,nd⟩)
      exact ⟨fun e => nm (e.symm ▸ Mc),tc,td⟩
    · rintro ⟨ne,tc,td⟩
      have nm : ¬M⊆T := fun tm => ne (Finset.Subset.antisymm tc ((both T).mpr ⟨td,tm⟩))
      exact ⟨Or.inr ⟨tc,nm⟩,fun v => v.elim (negD td) (fun v => v.2 td)⟩
  · ext T
    rw [Finset.mem_sdiff,h,g,exterior_union,exterior_union,
      local_circuit_faces _ _ _,local_circuit_faces _ _ _,
      Finset.mem_erase,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨h,ng⟩
      have nO : ¬faceOf O T := fun o => ng (Or.inl o)
      obtain ⟨tc,nd⟩ := h.resolve_left nO
      have tm : M⊆T := by
        by_contra nm
        exact ng (Or.inr ⟨tc,nm⟩)
      exact ⟨fun e => nd (e.symm ▸ Dc),tc,tm⟩
    · rintro ⟨ne,tc,tm⟩
      have nd : ¬D⊆T := fun td => ne (Finset.Subset.antisymm tc ((both T).mpr ⟨td,tm⟩))
      exact ⟨Or.inr ⟨tc,nd⟩,fun v => v.elim (negM tm) (fun v => v.2 tm)⟩

#print axioms circuit_face_difference
end KiwiLean.R420.Wall
