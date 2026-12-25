import KiwiLean.S0047.EnlargedTwistedColumns
/-! For every cut 2 ≤ k ≤ m/2 the first k tall columns, the middle,
and every short column are the literal three physical blocks of the same
self-conjugate source. In particular k=2,4 are available outside the k=3 range. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Shape ShortTail

def cutTop (k m b s:ℕ) := hAdd (middleSource (columnShape []) (m-k) (k-2))
    (ShortColumns.shape (m+b-1) s).transpose
def cutMid (k m:ℕ) := middleSource (columnShape []) k (m-2*k)
def cutBottom (k b s:ℕ) := hAdd (staircase k) (armShape b s)

lemma cutTop_rows (k m b s i:ℕ) :
    (cutTop k m b s).rowLen i=((m-k+(k-2))-i-(m-k-i))+
      (if i<m+b-1 then 2 else if i<m+b-1+s then 1 else 0):=by
  rw [cutTop,hAdd_row,middle_empty_rows,YoungDiagram.rowLen_transpose,short_height_at]

lemma cutMid_rows (k m i:ℕ) :
    (cutMid k m).rowLen i=k+(m-2*k)-i-(k-i):=middle_empty_rows ..

lemma cutBottom_rows {s:ℕ} (k b i:ℕ) (hs:1≤s) :
    (cutBottom k b s).rowLen i=(k-i)+(if i=0 then b+s-1 else if i=1 then b else 0):=by
  rw [cutBottom,hAdd_row,staircase_rowLen,arm_row _ _ _ hs]

theorem cut_full_shape {k m b s:ℕ} (hk:2≤k) (hm:2*k≤m) (hs:1≤s):
    hAdd (hAdd (cutTop k m b s) (cutMid k m)) (cutBottom k b s)=enlarged m b s (by omega) hs:=by
  rw [←endcap_source m k b s (by omega) hs (by omega),prefix_source]
  apply eq_of_rows;intro i
  simp only [cutBottom,hAdd_row,cutTop_rows,cutMid_rows,staircase_rowLen,
    YoungDiagram.rowLen_transpose,short_height_at]
  omega

#print axioms cut_full_shape
end
end KiwiLean.S0047.ColumnLR
