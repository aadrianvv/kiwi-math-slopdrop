import KiwiLean.R007.Durfee

/-! Independent right/lower Young diagrams parameterize all shapes at each
Durfee side. Reconstruction uses the actual disjoint sets of cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram

private def shiftR (d : ℕ) (z : ℕ×ℕ) : ℕ×ℕ := (z.1,d+z.2)
private def shiftL (d : ℕ) (z : ℕ×ℕ) : ℕ×ℕ := (d+z.2,z.1)
private def square (d : ℕ) := Finset.range d ×ˢ Finset.range d

private def region (d : ℕ) (r l : Thin d) :=
  square d ∪ r.val.cells.image (shiftR d) ∪ l.val.cells.image (shiftL d)

private theorem mem_shiftR (d : ℕ) (μ : YoungDiagram) (i j : ℕ) :
    (i,j) ∈ μ.cells.image (shiftR d) ↔ d≤j ∧ (i,j-d)∈μ := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,e⟩ := Finset.mem_image.mp h
    change (a,d+b)=(i,j) at e
    cases e
    simpa using And.intro (Nat.le_add_right d b) hab
  · rintro ⟨hj,h⟩
    exact Finset.mem_image.mpr ⟨(i,j-d),h,Prod.ext rfl (by dsimp [shiftR];omega)⟩

private theorem mem_shiftL (d : ℕ) (μ : YoungDiagram) (i j : ℕ) :
    (i,j) ∈ μ.cells.image (shiftL d) ↔ d ≤ i ∧ (j,i-d)∈μ := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,e⟩ := Finset.mem_image.mp h
    change (d+b,a)=(i,j) at e
    cases e
    simpa using And.intro (Nat.le_add_right d b) hab
  · rintro ⟨hi,h⟩
    exact Finset.mem_image.mpr ⟨(j,i-d),h,Prod.ext (by dsimp [shiftL];omega) rfl⟩

private theorem region_iff (d : ℕ) (r l : Thin d) (i j : ℕ) :
    (i,j)∈region d r l ↔ (i<d ∧ j<d) ∨ (d≤j ∧ (i,j-d)∈r.val) ∨ (d ≤ i ∧ (j,i-d)∈l.val) := by
  simp only [region,square,Finset.mem_union,Finset.mem_product,Finset.mem_range,mem_shiftR,mem_shiftL,or_assoc]

/-- Add a square and its independent right-hand and transposed lower wings. -/
def glue (d : ℕ) (r l : Thin d) : YoungDiagram where
  cells := region d r l
  isLowerSet := by
    rintro ⟨u,v⟩ ⟨i,j⟩ ⟨hi,hj⟩ H
    change (u,v)∈region d r l at H
    change (i,j)∈region d r l
    rw [region_iff] at H ⊢
    rcases H with ⟨a,b⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl ⟨lt_of_le_of_lt hi a,lt_of_le_of_lt hj b⟩
    · by_cases s:j<d
      · exact Or.inl ⟨lt_of_le_of_lt hi (r.property _ _ h),s⟩
      · exact Or.inr (Or.inl ⟨Nat.le_of_not_gt s,r.val.up_left_mem hi (Nat.sub_le_sub_right hj d) h⟩)
    · by_cases s:i<d
      · exact Or.inl ⟨s,lt_of_le_of_lt hj (l.property _ _ h)⟩
      · exact Or.inr (Or.inr ⟨Nat.le_of_not_gt s,l.val.up_left_mem hj (Nat.sub_le_sub_right hi d) h⟩)

theorem glue_mem (d : ℕ) (r l : Thin d) (i j : ℕ) :
    (i,j)∈glue d r l ↔ (i<d ∧ j<d) ∨ (d≤j ∧ (i,j-d)∈r.val) ∨ (d ≤ i ∧ (j,i-d)∈l.val) :=
  region_iff d r l i j

@[simp] theorem strip_glue (d : ℕ) (r l : Thin d) : strip (glue d r l) d=r.val := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [strip_mem,glue_mem]
  simp only [Nat.add_sub_cancel_left,Nat.le_add_right,true_and]
  constructor
  · rintro (h|h|h)
    · omega
    · exact h
    · have lt := l.property _ _ h.2
      omega
  · exact fun h => Or.inr (Or.inl h)

theorem glue_transpose (d : ℕ) (r l : Thin d) : (glue d r l).transpose=glue d l r := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [YoungDiagram.mem_transpose]
  change (j,i)∈glue d r l ↔ (i,j)∈glue d l r
  rw [glue_mem,glue_mem]
  tauto

@[simp] theorem side_glue (d : ℕ) (r l : Thin d) : side (glue d r l)=d := by
  apply Nat.le_antisymm
  · by_contra! h
    have H := (glue_mem _ _ _ d d).1 ((diagonal_iff _ d).2 h)
    rcases H with h|h|h
    · exact (Nat.lt_irrefl d) h.1
    · exact (Nat.lt_irrefl d) (r.property _ _ h.2)
    · exact (Nat.lt_irrefl d) (l.property _ _ h.2)
  · by_contra! h
    exact side_missing _ ((glue_mem _ _ _ _ _).2 (Or.inl ⟨h,h⟩))

theorem glue_as_union (d : ℕ) (r l : Thin d) :
    (glue d r l).cells = ((Finset.range d ×ˢ Finset.range d) ∪
      r.val.cells.image (fun z:ℕ×ℕ=>(z.1,d+z.2))) ∪
      l.val.cells.image (fun z:ℕ×ℕ=>(d+z.2,z.1)) := rfl
#print axioms glue_as_union
#print axioms strip_glue
#print axioms glue_transpose
#print axioms side_glue
end KiwiLean.R007
