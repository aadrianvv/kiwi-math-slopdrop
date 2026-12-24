import KiwiLean.R404.TriangularCutFaces

/-! R404: integrate the Z/2 cocycle of a selected cut-edge component
on the actual triangular lattice by summing horizontal marks from
a line left of its support. The two triangular face equations give
the vertical and diagonal increments exactly. This is a finite
combinatorial separation argument, without Jordan/outer-face input. -/

noncomputable section

open Set Relation Finset Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def cutPotential (P : CutEdge → ZMod 2) (l : ℤ) (x : Site) : ZMod 2 :=
  ∑ i ∈ Finset.Ico l x.1, P (hEdge i x.2)

theorem cutPotential_eq_zero_of_le (P : CutEdge → ZMod 2) (l : ℤ)
    (x : Site) (hx : x.1 ≤ l) : cutPotential P l x = 0 := by
  rw [cutPotential,Finset.Ico_eq_empty_of_le hx,Finset.sum_empty]

theorem cutPotential_horizontal (P : CutEdge → ZMod 2) (l : ℤ)
    (hLeft : ∀ i j, i < l → P (hEdge i j) = 0) (i j : ℤ) :
    cutPotential P l (i+1,j) = cutPotential P l (i,j) + P (hEdge i j) := by
  by_cases hi : l ≤ i
  · have he : Finset.Ico l (i+1) = insert i (Finset.Ico l i) := by
      ext k
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    have hni : i ∉ Finset.Ico l i := by simp
    unfold cutPotential
    simp only [he,Finset.sum_insert hni,add_comm]
  · have hi' : i < l := lt_of_not_ge hi
    rw [cutPotential_eq_zero_of_le P l (i+1,j) (by change i+1 ≤ l; omega),
      cutPotential_eq_zero_of_le P l (i,j) hi'.le,hLeft i j hi',zero_add]

theorem cutPotential_vertical (P : CutEdge → ZMod 2) (l : ℤ)
    (hLeftH : ∀ i j, i < l → P (hEdge i j) = 0)
    (hLeftV : ∀ i j, i ≤ l → P (vEdge i j) = 0)
    (hLow : ∀ i j, P (vEdge i j) + P (dEdge i j) = P (hEdge i j))
    (hUp : ∀ i j, P (dEdge i j) + P (vEdge (i+1) j) = P (hEdge i (j+1)))
    (i j : ℤ) : cutPotential P l (i,j+1) = cutPotential P l (i,j) + P (vEdge i j) := by
  have hb (x : ℤ) (hx : x ≤ l) : cutPotential P l (x,j+1) = cutPotential P l (x,j) + P (vEdge x j) := by
    rw [cutPotential_eq_zero_of_le P l (x,j+1) hx,cutPotential_eq_zero_of_le P l (x,j) hx,
      hLeftV x j hx,zero_add]
  refine Int.inductionOn' i l (hb l le_rfl) ?_ ?_
  · intro a _ ha
    have hS : P (vEdge a j)+P (hEdge a (j+1)) = P (hEdge a j)+P (vEdge (a+1) j) := by
      rw [← hLow a j,← hUp a j]
      abel
    rw [cutPotential_horizontal P l hLeftH a (j+1),cutPotential_horizontal P l hLeftH a j,
      ha,add_assoc,hS,← add_assoc]
  · intro a ha _
    exact hb (a-1) (by omega)

theorem cutPotential_diagonal (P : CutEdge → ZMod 2) (l : ℤ)
    (hLeftH : ∀ i j, i < l → P (hEdge i j) = 0)
    (hLeftV : ∀ i j, i ≤ l → P (vEdge i j) = 0)
    (hLow : ∀ i j, P (vEdge i j) + P (dEdge i j) = P (hEdge i j))
    (hUp : ∀ i j, P (dEdge i j) + P (vEdge (i+1) j) = P (hEdge i (j+1)))
    (i j : ℤ) : cutPotential P l (i+1,j) = cutPotential P l (i,j+1) + P (dEdge i j) := by
  rw [cutPotential_horizontal P l hLeftH i j,
    cutPotential_vertical P l hLeftH hLeftV hLow hUp i j,add_assoc,hLow]

theorem cutPotential_edge (P : CutEdge → ZMod 2) (l : ℤ)
    (hLeftH : ∀ i j, i < l → P (hEdge i j) = 0)
    (hLeftV : ∀ i j, i ≤ l → P (vEdge i j) = 0)
    (hLow : ∀ i j, P (vEdge i j) + P (dEdge i j) = P (hEdge i j))
    (hUp : ∀ i j, P (dEdge i j) + P (vEdge (i+1) j) = P (hEdge i (j+1))) (e : CutEdge) :
    cutPotential P l (cutEdgeEnd e) = cutPotential P l (cutEdgeStart e) + P e := by
  rcases e with ⟨i,j,a⟩
  cases a with
  | horizontal => exact cutPotential_horizontal P l hLeftH i j
  | vertical => exact cutPotential_vertical P l hLeftH hLeftV hLow hUp i j
  | diagonal => exact cutPotential_diagonal P l hLeftH hLeftV hLow hUp i j

theorem exists_cutEdge_of_adjacent {x y : Site} (h : adjacent x y) :
    ∃ e : CutEdge, (cutEdgeStart e = x ∧ cutEdgeEnd e = y) ∨
      (cutEdgeStart e = y ∧ cutEdgeEnd e = x) := by
  have he (z : Site) (d : UnitDir) :
      ∃ e : CutEdge, cutEdgeStart e = z ∧ cutEdgeEnd e = z+unitStep d := by
    cases d with
    | east => exact ⟨hEdge z.1 z.2,rfl,by ext <;> simp [hEdge,cutEdgeEnd,unitStep]⟩
    | north => exact ⟨vEdge z.1 z.2,rfl,by ext <;> simp [vEdge,cutEdgeEnd,unitStep]⟩
    | southeast => exact ⟨dEdge z.1 (z.2-1),by ext <;> simp [dEdge,cutEdgeStart],
        by ext <;> simp [dEdge,cutEdgeEnd,unitStep,sub_eq_add_neg]⟩
  obtain ⟨d,h | h⟩ := adjacent_has_unit_orientation h
  · obtain ⟨e,he₁,he₂⟩ := he x d
    exact ⟨e,Or.inl ⟨he₁,he₂.trans h.symm⟩⟩
  · obtain ⟨e,he₁,he₂⟩ := he y d
    exact ⟨e,Or.inr ⟨he₁,he₂.trans h.symm⟩⟩

theorem cutPotential_eq_of_walk_no_marks (P : CutEdge → ZMod 2) (l : ℤ)
    (hLeftH : ∀ i j, i < l → P (hEdge i j) = 0)
    (hLeftV : ∀ i j, i ≤ l → P (vEdge i j) = 0)
    (hLow : ∀ i j, P (vEdge i j) + P (dEdge i j) = P (hEdge i j))
    (hUp : ∀ i j, P (dEdge i j) + P (vEdge (i+1) j) = P (hEdge i (j+1)))
    {U : Set Site} (hU : ∀ e : CutEdge, cutEdgeStart e ∈ U → cutEdgeEnd e ∈ U → P e = 0)
    {x y : Site} (h : Walk U x y) : cutPotential P l x = cutPotential P l y := by
  obtain ⟨hx,h⟩ := h
  induction h with
  | refl => rfl
  | @tail a b h' he ih =>
    have ha := Walk.target_mem (show Walk U x a from ⟨hx,h'⟩)
    obtain ⟨e,⟨he₁,he₂⟩ | ⟨he₁,he₂⟩⟩ := exists_cutEdge_of_adjacent he.1
    · have hPe := hU e (he₁.symm ▸ ha) (he₂.symm ▸ he.2)
      have hh := cutPotential_edge P l hLeftH hLeftV hLow hUp e
      rw [he₁,he₂,hPe,add_zero] at hh
      exact ih.trans hh.symm
    · have hPe := hU e (he₁.symm ▸ he.2) (he₂.symm ▸ ha)
      have hh := cutPotential_edge P l hLeftH hLeftV hLow hUp e
      rw [he₁,he₂,hPe,add_zero] at hh
      exact ih.trans hh

#print axioms cutPotential_edge
#print axioms cutPotential_eq_of_walk_no_marks

end KiwiLean.R404.Triangular
