import KiwiLean.R007.StrictMiddle
import KiwiLean.R007.FrobeniusCells
/-! The threshold diagram with shifted upper and lower Frobenius profiles
both equal to the intermediate strict vector. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace KiwiLean.R007
open YoungDiagram Finset
structure Shelf (d:ℕ) where
  c : ℕ→ℕ
  pos : ∀i<d,0<c i
  decreasing : StrictOn c d
namespace Shelf
variable {d:ℕ}
def roof (p:Shelf d)(i:ℕ):ℕ := i+p.c i
def width (p:Shelf d):ℕ := d+p.c 0+1
theorem roof_anti (p:Shelf d){i j:ℕ}(ij:i≤j)(jd:j<d):p.roof j≤p.roof i := by
  induction j with
  | zero =>
    have ei:i=0:=by omega
    rw [ei]
  | succ j ih =>
    by_cases e:i=j+1
    · simp [e]
    · have h:=ih (by omega) (by omega)
      have s:=p.decreasing j (j+1) (Nat.lt_succ_self j) jd
      unfold roof at h ⊢
      omega
theorem roof_covers (p:Shelf d){i:ℕ}(iD:i<d):d≤p.roof i := by
  have H:=p.roof_anti (i:=i) (j:=d-1) (by omega) (by omega)
  have L:=p.pos (d-1) (by omega)
  unfold roof at H ⊢; omega
theorem roof_room (p:Shelf d){i:ℕ}(iD:i<d):p.roof i<p.width := by
  have H:=p.roof_anti (i:=0) (j:=i) (Nat.zero_le _) iD
  unfold roof width at *; omega
def inside (p:Shelf d)(i j:ℕ):Prop :=
  (i<d ∧ j<p.roof i) ∨ (j<d ∧ i≤p.roof j)
theorem inside_room (p:Shelf d){i j:ℕ}(h:p.inside i j):i<p.width ∧ j<p.width := by
  rcases h with ⟨iD,jR⟩|⟨jD,iR⟩
  · have R:=p.roof_room iD; unfold width at *; omega
  · have R:=p.roof_room jD; unfold width at *; omega
def shape (p:Shelf d):YoungDiagram where
  cells := (range p.width ×ˢ range p.width).filter (fun z=>p.inside z.1 z.2)
  isLowerSet := by
    rintro ⟨x,y⟩ ⟨i,j⟩ ⟨ix,jy⟩ h
    obtain ⟨_,H⟩:=mem_filter.mp h
    have H':p.inside i j:=by
      rcases H with ⟨a,b⟩|⟨a,b⟩
      · exact Or.inl ⟨ix.trans_lt a,(jy.trans_lt b).trans_le (p.roof_anti ix a)⟩
      · exact Or.inr ⟨jy.trans_lt a,(ix.trans b).trans (p.roof_anti jy a)⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (p.inside_room H').1,mem_range.mpr (p.inside_room H').2⟩,H'⟩
theorem mem_shape (p:Shelf d)(i j:ℕ):(i,j)∈p.shape ↔ p.inside i j := by
  change (i,j)∈(range p.width ×ˢ range p.width).filter (fun z:ℕ×ℕ=>p.inside z.1 z.2) ↔ _
  constructor
  · exact fun h=>(mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (p.inside_room h).1,mem_range.mpr (p.inside_room h).2⟩,h⟩
theorem row_shape (p:Shelf d){i:ℕ}(h:i<d):p.shape.rowLen i=p.roof i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [←mem_iff_lt_rowLen,p.mem_shape]
  constructor
  · exact fun H=>H.elim And.right (fun q=>q.1.trans_le (p.roof_covers h))
  · exact fun q=>Or.inl ⟨h,q⟩
theorem col_shape (p:Shelf d){i:ℕ}(h:i<d):p.shape.colLen i=p.roof i+1 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [←mem_iff_lt_colLen,p.mem_shape]
  constructor
  · rintro (⟨q,_⟩|⟨_,q⟩)
    · have :=p.roof_covers h; omega
    · omega
  · exact fun q=>Or.inr ⟨h,by omega⟩
@[simp] theorem side_shape (p:Shelf d):side p.shape=d := by
  apply Nat.le_antisymm
  · by_contra! h
    have H:=(p.mem_shape d d).mp ((diagonal_iff _ _).mpr h)
    rcases H with h|h <;> exact (Nat.lt_irrefl d) h.1
  · by_contra! h
    apply side_missing p.shape
    exact (p.mem_shape _ _).mpr (Or.inl ⟨h,h.trans_le (p.roof_covers h)⟩)
theorem upper_eq (p:Shelf d){i:ℕ}(hi:i<d):upperArm p.shape i=p.c i := by
  simp [upperArm,p.row_shape hi,roof]
theorem lower_eq (p:Shelf d){i:ℕ}(hi:i<d):lowerLeg p.shape i=p.c i := by
  rw [lowerLeg,p.col_shape hi,roof]; omega
theorem upper_pref (p:Shelf d){k:ℕ}(hk:k≤d):pref (upperArm p.shape) k=pref p.c k :=
  sum_congr rfl fun _ hi=>p.upper_eq ((mem_range.mp hi).trans_le hk)
theorem lower_pref (p:Shelf d){k:ℕ}(hk:k≤d):pref (lowerLeg p.shape) k=pref p.c k :=
  sum_congr rfl fun _ hi=>p.lower_eq ((mem_range.mp hi).trans_le hk)
theorem area_shape (p:Shelf d):p.shape.card=2*pref p.c d := by
  rw [frobenius_area,p.side_shape,p.upper_pref le_rfl,p.lower_pref le_rfl,two_mul]
#print axioms side_shape
#print axioms area_shape
end Shelf
end KiwiLean.R007