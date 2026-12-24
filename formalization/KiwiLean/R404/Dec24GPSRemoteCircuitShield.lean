import KiwiLean.R398.ArmShield
import KiwiLean.R398.ArmRefresh

/-! Outside endpoints are insensitive to the interior of an open circuit.
The circuit need not be wired to the measured outer boundary. This
pathwise fact makes the second distant box an exterior observation
on the shielding event in the GPS area second-moment argument. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set KiwiLean.R404.Triangular KiwiLean.R398.Arm

theorem delete_open_circuit_interior {T : Set Site} (C : LatticeCycle)
    (openC : C.vertices ⊆ T) {x y : Site} (ox : x ∉ C.inside 0) (oy : y ∉ C.inside 0) :
    Walk T x y ↔ Walk (T \ C.inside 0) x y := by
  refine ⟨?_,fun w => w.mono sdiff_subset⟩
  intro w
  let I := C.inside 0
  have insideFree : C.vertices ⊆ T \ I := fun _ h => ⟨openC h,fun k =>
    Set.disjoint_left.mp (C.inside_disjoint_vertices 0) k h⟩
  have traverse (z : Site) (h : Walk T x z) :
      (z ∉ I ∧ Walk (T \ I) x z) ∨ (z ∈ I ∧ ∃v∈C.vertices,Walk (T \ I) x v) := by
    obtain ⟨hx,path⟩ := h
    induction path with
    | refl => exact Or.inl ⟨ox,Walk.refl ⟨hx,ox⟩⟩
    | @tail a b _ e ih =>
      rcases ih with ⟨oa,wa⟩|⟨ia,v,hv,wv⟩
      · by_cases ib : b∈I
        · exact Or.inr ⟨ib,a,C.adjacent_leave_inside ib (adjacent_symm e.1) oa,wa⟩
        · exact Or.inl ⟨ib,wa.tail e.1 ⟨e.2,ib⟩⟩
      · by_cases ib : b∈I
        · exact Or.inr ⟨ib,v,hv,wv⟩
        · exact Or.inl ⟨ib,wv.trans ((C.walk_vertices hv (C.adjacent_leave_inside ia e.1 ib)).mono insideFree)⟩
  exact ((traverse y w).resolve_right (fun k => oy k.1)).2

theorem outside_wired_under_open_circuit {U : Set Site} (C : LatticeCycle)
    (cover : C.inside 0 ⊆ U) {w v : Config} (openC : C.vertices ⊆ openSites w)
    (same : ∀z∉C.inside 0,w z = v z) {y : Site} (away : y∉C.inside 0) :
    y∈wired U w ↔ y∈wired U v := by
  have available : (openSites w ∪ Uᶜ) \ C.inside 0 = (openSites v ∪ Uᶜ) \ C.inside 0 := by
    ext z
    by_cases h : z∈C.inside 0
    · simp [h]
    · change ((w z=true ∨ z∈Uᶜ) ∧ z∉C.inside 0) ↔ ((v z=true ∨ z∈Uᶜ) ∧ z∉C.inside 0)
      rw [same z h]
  have oc : C.vertices ⊆ openSites v := fun z hz => (same z
    (fun h => Set.disjoint_left.mp (C.inside_disjoint_vertices 0) h hz)).symm.trans (openC hz)
  constructor
  · rintro ⟨x,out,path⟩
    refine ⟨x,out,?_⟩
    have old := (delete_open_circuit_interior C (openC.trans subset_union_left)
      (fun h => out (cover h)) away).mp path
    rw [available] at old
    exact old.mono sdiff_subset
  · rintro ⟨x,out,path⟩
    refine ⟨x,out,?_⟩
    have old := (delete_open_circuit_interior C (oc.trans subset_union_left)
      (fun h => out (cover h)) away).mp path
    rw [←available] at old
    exact old.mono sdiff_subset

#print axioms outside_wired_under_open_circuit
end KiwiLean.R404.GPSOccupation
end
