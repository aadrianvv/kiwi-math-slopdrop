import KiwiLean.R007.DurfeeAssembly
/-! Genuine inverse for the two wings of the fixed-side Durfee decomposition. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram
def cutSide (d:ℕ) (u:{μ:YoungDiagram // side μ=d}):Thin d × Thin d :=
  (arm u.val d (by simpa only [u.property] using side_missing u.val),
   arm u.val.transpose d (by simpa only [side_transpose,u.property] using side_missing u.val.transpose))
theorem reconstruct (d:ℕ) (u:{μ:YoungDiagram // side μ=d}):
    glue d (cutSide d u).1 (cutSide d u).2=u.val := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [glue_mem]
  change ((i<d ∧ j<d) ∨ (d≤j ∧ (i,j-d)∈strip u.val d) ∨
    (d ≤ i ∧ (j,i-d)∈strip u.val.transpose d)) ↔ (i,j)∈u.val
  rw [strip_mem,strip_mem,YoungDiagram.mem_transpose]
  change ((i<d ∧ j<d) ∨ (d≤j ∧ (i,d+(j-d))∈u.val) ∨
    (d ≤ i ∧ (d+(i-d),j)∈u.val)) ↔ (i,j)∈u.val
  constructor
  · rintro (⟨hi,hj⟩|⟨hj,h⟩|⟨hi,h⟩)
    · apply square_mem u.val <;> simpa only [u.property]
    · simpa only [show d+(j-d)=j by omega] using h
    · simpa only [show d+(i-d)=i by omega] using h
  · intro h
    by_cases hj:j<d
    · by_cases hi:i<d
      · exact Or.inl ⟨hi,hj⟩
      · exact Or.inr (Or.inr ⟨by omega,by simpa only [show d+(i-d)=i by omega] using h⟩)
    · exact Or.inr (Or.inl ⟨by omega,by simpa only [show d+(j-d)=j by omega] using h⟩)
def fixedSideEquiv (d:ℕ): {μ:YoungDiagram // side μ=d} ≃ Thin d × Thin d where
  toFun := cutSide d
  invFun z := ⟨glue d z.1 z.2,side_glue _ _ _⟩
  left_inv u := Subtype.ext (reconstruct d u)
  right_inv := by
    rintro ⟨r,l⟩
    apply Prod.ext
    · apply Subtype.ext
      exact strip_glue d r l
    · apply Subtype.ext
      change strip (glue d r l).transpose d=l.val
      rw [glue_transpose,strip_glue]
#print axioms reconstruct
#print axioms fixedSideEquiv
end KiwiLean.R007
