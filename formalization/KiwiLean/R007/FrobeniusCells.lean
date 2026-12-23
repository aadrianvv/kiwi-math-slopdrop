import KiwiLean.R007.DurfeeDominance
import KiwiLean.R007.PrefixTransfers
/-! Genuine strict Frobenius profiles. The upper profile includes its
diagonal cell; the lower profile does not. Their sums partition all cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram Finset
def upperArm (μ:YoungDiagram)(i:ℕ):ℕ := μ.rowLen i-i
def lowerLeg (μ:YoungDiagram)(i:ℕ):ℕ := μ.colLen i-(i+1)
theorem side_le_row (μ:YoungDiagram){i:ℕ}(hi:i<side μ):side μ≤μ.rowLen i := by
  by_contra! h
  exact (Nat.lt_irrefl _) (mem_iff_lt_rowLen.mp (square_mem μ hi h))
theorem side_le_col (μ:YoungDiagram){i:ℕ}(hi:i<side μ):side μ≤μ.colLen i := by
  simpa only [side_transpose,rowLen_transpose] using side_le_row μ.transpose (by simpa only [side_transpose] using hi)
theorem upperArm_pos (μ:YoungDiagram){i:ℕ}(hi:i<side μ):0<upperArm μ i:=by
  have H:=side_le_row μ hi; unfold upperArm; omega
theorem upperArm_strict (μ:YoungDiagram){i j:ℕ}(ij:i<j)(jd:j<side μ):upperArm μ j<upperArm μ i:=by
  have U:=μ.rowLen_anti i j ij.le
  have V:=side_le_row μ jd
  unfold upperArm; omega
theorem lowerLeg_strict (μ:YoungDiagram){i j:ℕ}(ij:i<j)(jd:j<side μ):lowerLeg μ j<lowerLeg μ i:=by
  have U:=μ.colLen_anti i j ij.le
  have V:=side_le_col μ jd
  unfold lowerLeg; omega
theorem frob_rows (μ:YoungDiagram){k:ℕ}(hk:k≤side μ):
    rowPrefix μ k=pref id k+pref (upperArm μ) k := by
  rw [rowPrefix,pref,pref,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have I:=mem_range.mp hi
  have H:=side_le_row μ (I.trans_le hk)
  change μ.rowLen i=i+(μ.rowLen i-i)
  omega
theorem frob_cols (μ:YoungDiagram){k:ℕ}(hk:k≤side μ):
    colPrefix μ k=pref id k+k+pref (lowerLeg μ) k := by
  calc colPrefix μ k=∑i∈range k,((i+1)+lowerLeg μ i) := by
        apply Finset.sum_congr rfl; intro i hi
        have H:=side_le_col μ ((mem_range.mp hi).trans_le hk)
        have I:=mem_range.mp hi
        unfold lowerLeg; omega
       _ = _ := by simp [Finset.sum_add_distrib,pref]
def hook (μ:YoungDiagram)(i:ℕ):Finset (ℕ×ℕ) := μ.cells.filter (fun z=>min z.1 z.2=i)
theorem hook_split (μ:YoungDiagram)(i:ℕ): hook μ i =
    ({i}×ˢFinset.Ico i (μ.rowLen i)) ∪ (Finset.Ico (i+1) (μ.colLen i) ×ˢ {i}) := by
  ext ⟨x,y⟩
  simp only [hook,mem_filter,mem_union,mem_product,mem_singleton,Finset.mem_Ico]
  constructor
  · rintro ⟨h,e⟩
    by_cases xy:x≤y
    · have h':x=i:=by simpa only [min_eq_left xy] using e
      rw [←h']; exact Or.inl ⟨rfl,xy,mem_iff_lt_rowLen.mp h⟩
    · have h':y=i:=by simpa only [min_eq_right (Nat.le_of_not_ge xy)] using e
      rw [←h']; exact Or.inr ⟨⟨by omega,mem_iff_lt_colLen.mp h⟩,rfl⟩
  · rintro (⟨rfl,xy,h⟩|⟨⟨yx,h⟩,rfl⟩)
    · exact ⟨mem_iff_lt_rowLen.mpr h,min_eq_left xy⟩
    · exact ⟨mem_iff_lt_colLen.mpr h,min_eq_right (by omega)⟩
theorem hook_card (μ:YoungDiagram)(i:ℕ):(hook μ i).card=upperArm μ i+lowerLeg μ i := by
  rw [hook_split,Finset.card_union_of_disjoint]
  · simp [upperArm,lowerLeg]
  · apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h g
    simp only [mem_product,mem_singleton,Finset.mem_Ico] at h g
    omega
theorem frobenius_area (μ:YoungDiagram):μ.card=pref (upperArm μ) (side μ)+pref (lowerLeg μ) (side μ) := by
  have M (z:ℕ×ℕ)(hz:z∈μ.cells):min z.1 z.2 ∈ range (side μ) := by
    rcases z with ⟨i,j⟩
    exact mem_range.mpr ((below_or_right μ hz).elim (fun k=>(min_le_left _ _).trans_lt k) (fun k=>(min_le_right _ _).trans_lt k))
  change μ.cells.card=_
  rw [Finset.card_eq_sum_card_fiberwise M,pref,pref,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>hook_card μ i
theorem graphic_iff_hook_bounds (μ:YoungDiagram):GraphicCuts μ ↔
    ∀k≤side μ,pref (upperArm μ) k≤pref (lowerLeg μ) k := by
  constructor <;> intro H k hk
  · have E:=H k hk
    rw [frob_rows _ hk,frob_cols _ hk] at E
    omega
  · rw [frob_rows _ hk,frob_cols _ hk]
    have E:=H k hk
    omega
#print axioms frobenius_area
#print axioms graphic_iff_hook_bounds
end KiwiLean.R007