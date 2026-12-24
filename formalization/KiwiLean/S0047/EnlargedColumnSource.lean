import KiwiLean.S0047.EnlargedArmTransfer
import KiwiLean.S0047.EnlargedGapPortCells
/-! Identifies every adjacent physical column of the middle palette and both parities of
the endcap with the very same enlarged staircase used by the all-degree witness. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Shape

def columnPrefix (α:YoungDiagram) (k:ℕ):ℕ→YoungDiagram
 | 0=>α
 | 1=>hAdd α (rect (k+1) 1)
 | l+2=>hAdd (columnPrefix α k l) (ShortColumns.shape (k+l+1) 1).transpose

lemma short_height_at (q s i:ℕ):(ShortColumns.shape q s).colLen i=
   if i<q then 2 else if i<q+s then 1 else 0:=by
  apply col_via_rows;intro j;rw [Balance.short_rowLen];split_ifs <;>omega

theorem prefix_source (σ:YoungDiagram) (k:ℕ):∀l,
    columnPrefix (hAdd (staircase k) σ) k l=hAdd (staircase (k+l)) σ
 | 0=>rfl
 | 1=>by
   apply eq_of_rows;intro i
   simp only [columnPrefix,hAdd_row,rect_row,staircase_rowLen];split_ifs <;>omega
 | l+2=>by
   rw [columnPrefix,prefix_source σ k l]
   apply eq_of_rows;intro i
   simp only [hAdd_row,YoungDiagram.rowLen_transpose,short_height_at,staircase_rowLen];split_ifs <;>omega

theorem endcap_source (m k b s:ℕ) (hm:4≤m) (hs:1≤s) (hk:k≤m-2):
  hAdd (columnPrefix (hAdd (staircase k) (armShape b s)) k (m-k-2))
    (ShortColumns.shape (m+b-1) s).transpose=enlarged m b s hm hs:=by
  rw [prefix_source,show k+(m-k-2)=m-2 by omega]
  apply eq_of_rows;intro i
  have E:(enlarged m b s hm hs).rowLen i=(enlarged m b s hm hs).colLen i:=by
    calc _=((enlarged m b s hm hs).transpose).rowLen i:=by rw [enlarged_self_transpose]
         _=_:=YoungDiagram.rowLen_transpose ..
  rw [E,enlarged_colLen,hAdd_row,hAdd_row,staircase_rowLen,arm_row _ _ _ hs,YoungDiagram.rowLen_transpose,short_height_at]
  unfold enlargedHeight
  split_ifs <;>omega

#print axioms prefix_source
#print axioms endcap_source
end
end KiwiLean.S0047.ColumnLR
