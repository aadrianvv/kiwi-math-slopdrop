import KiwiLean.R404.TriangularStarBoundaryWinding

/-! R404: every edge with nonzero coefficient in the signed
triangular-star boundary has both endpoints outside the finite set
and each adjacent to it. Interior edges cancel because both their
incident faces then meet the set. -/

noncomputable section

open Set Finset
open scoped Classical

namespace KiwiLean.R404.Triangular

private def faceTouched (A : Finset Site) (i j : ℤ) (u : Bool) : Prop :=
  ∃ x ∈ faceSites i j u, x ∈ A

private theorem faceTouched_lower (A : Finset Site) (i j : ℤ) :
    faceTouched A i j false ↔ (i,j) ∈ starLowerOrigins A := by
  rw [mem_starLowerOrigins]
  simp [faceTouched,faceSites]

private theorem faceTouched_upper (A : Finset Site) (i j : ℤ) :
    faceTouched A i j true ↔ (i,j) ∈ starUpperOrigins A := by
  rw [mem_starUpperOrigins]
  simp [faceTouched,faceSites]

private theorem not_iff_of_ne_mark_sub {P Q : Prop}
    (h : DartLoop.mark P - DartLoop.mark Q ≠ 0) : ¬(P ↔ Q) := by
  intro hEq
  exact h (by rw [propext hEq,sub_self])

private theorem exteriorNeighbors_of_one_touched (A : Finset Site) {e : CutEdge}
    {i j k l : ℤ} {u v : Bool} (hl : e ∈ faceEdges i j u) (hr : e ∈ faceEdges k l v)
    (h : ¬(faceTouched A i j u ↔ faceTouched A k l v)) :
    cutEdgeStart e ∈ exteriorNeighbors (A : Set Site) ∧ cutEdgeEnd e ∈ exteriorNeighbors (A : Set Site) := by
  have hL := edgeEndpoints_mem_faceSites hl
  have hR := edgeEndpoints_mem_faceSites hr
  have hS : cutEdgeStart e ∉ A := fun hs => h ⟨fun _ => ⟨_,hR.1,hs⟩,fun _ => ⟨_,hL.1,hs⟩⟩
  have hE : cutEdgeEnd e ∉ A := fun hs => h ⟨fun _ => ⟨_,hR.2,hs⟩,fun _ => ⟨_,hL.2,hs⟩⟩
  have hFrom {a : Site} {i j : ℤ} {u : Bool} (ha : a ∈ faceSites i j u)
      (haA : a ∈ A) (hs : cutEdgeStart e ∈ faceSites i j u) (he : cutEdgeEnd e ∈ faceSites i j u) :
      cutEdgeStart e ∈ exteriorNeighbors (A : Set Site) ∧ cutEdgeEnd e ∈ exteriorNeighbors (A : Set Site) := by
    refine ⟨⟨hS,a,haA,?_⟩,⟨hE,a,haA,?_⟩⟩
    · exact (faceSites_adjacent_or_eq ha hs).resolve_left (fun h => hS (h ▸ haA))
    · exact (faceSites_adjacent_or_eq ha he).resolve_left (fun h => hE (h ▸ haA))
  by_cases hL' : faceTouched A i j u
  · obtain ⟨a,ha,haA⟩ := hL'
    exact hFrom ha haA hL.1 hL.2
  · have hR' : faceTouched A k l v := by
      by_contra hn
      exact h (iff_of_false hL' hn)
    obtain ⟨a,ha,haA⟩ := hR'
    exact hFrom ha haA hR.1 hR.2

theorem exteriorNeighbors_of_starBoundaryChain_nonzero (A : Finset Site) {e : CutEdge}
    (h : starBoundaryChain A e ≠ 0) :
    cutEdgeStart e ∈ exteriorNeighbors (A : Set Site) ∧ cutEdgeEnd e ∈ exteriorNeighbors (A : Set Site) := by
  rcases e with ⟨i,j,e⟩
  cases e with
  | horizontal =>
    change starBoundaryChain A (hEdge i j) ≠ 0 at h
    rw [starBoundaryChain_hEdge] at h
    refine exteriorNeighbors_of_one_touched A (i := i) (j := j) (u := false)
      (k := i) (l := j-1) (v := true) (by simp [faceEdges,hEdge]) (by simp [faceEdges,hEdge]) ?_
    simpa only [faceTouched_lower,faceTouched_upper] using not_iff_of_ne_mark_sub h
  | vertical =>
    change starBoundaryChain A (vEdge i j) ≠ 0 at h
    rw [starBoundaryChain_vEdge] at h
    refine exteriorNeighbors_of_one_touched A (i := i-1) (j := j) (u := true)
      (k := i) (l := j) (v := false) (by simp [faceEdges,vEdge]) (by simp [faceEdges,vEdge]) ?_
    simpa only [faceTouched_upper,faceTouched_lower] using not_iff_of_ne_mark_sub h
  | diagonal =>
    change starBoundaryChain A (dEdge i j) ≠ 0 at h
    rw [starBoundaryChain_dEdge] at h
    refine exteriorNeighbors_of_one_touched A (i := i) (j := j) (u := true)
      (k := i) (l := j) (v := false) (by simp [faceEdges,dEdge]) (by simp [faceEdges,dEdge]) ?_
    simpa only [faceTouched_upper,faceTouched_lower] using not_iff_of_ne_mark_sub h

#print axioms exteriorNeighbors_of_starBoundaryChain_nonzero

end KiwiLean.R404.Triangular
