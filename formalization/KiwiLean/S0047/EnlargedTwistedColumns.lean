import KiwiLean.S0047.EnlargedMiddlePaletteReal
import KiwiLean.S0047.EnlargedColumnSource

/-! Literal sorted column decomposition for the three-block twisted proof.
A column split is proved on ordered lists, not merely up to permutation. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Shape ShortTail Finset

lemma hAdd_columns_ordered (A B:YoungDiagram)
    (sep:∀x∈A.transpose.rowLens,∀y∈B.transpose.rowLens,y≤x):
    A.transpose.rowLens++B.transpose.rowLens=(hAdd A B).transpose.rowLens:=by
  let L:=A.transpose.rowLens++B.transpose.rowLens
  have pos (x:ℕ) (hx:x∈L):0<x:=by
    rcases List.mem_append.mp hx with a|b
    · exact A.transpose.pos_of_mem_rowLens x a
    · exact B.transpose.pos_of_mem_rowLens x b
  have sorted:L.SortedGE:=(List.pairwise_append.mpr
    ⟨A.transpose.rowLens_sorted.pairwise,B.transpose.rowLens_sorted.pairwise,sep⟩).sortedGE
  rw [hAdd,columnShape_cols]
  change L=positiveSorted L
  apply List.Perm.eq_of_sortedGE sorted (positiveSorted_sorted L)
  have f:L.filter (fun x=>0<x)=L:=List.filter_eq_self.mpr fun x hx=>by simp [pos x hx]
  simpa only [f] using positiveSorted_perm L

lemma middle_empty_rows (k:ℕ) : ∀ l i,
    (middleSource (columnShape []) k l).rowLen i=k+l-i-(k-i)
 | 0,i=>by simp [middleSource,columnShape_rowLen]
 | 1,i=>by
    simp only [middleSource,hAdd_row,columnShape_rowLen,List.countP_nil,Nat.zero_add,rect_row]
    split_ifs <;>omega
 | l+2,i=>by
    rw [middleSource,hAdd_row,middle_empty_rows,YoungDiagram.rowLen_transpose,short_height_at]
    split_ifs <;>omega

def threeTop (m b s:ℕ):=hAdd (rect (m-2) 1) (ShortColumns.shape (m+b-1) s).transpose
def threeMid (m:ℕ):=middleSource (columnShape []) 3 (m-6)
def threeBottom (b s:ℕ):=hAdd (staircase 3) (armShape b s)

lemma threeTop_rows (m b s i:ℕ) : (threeTop m b s).rowLen i =
    (if i<m-2 then 1 else 0)+(if i<m+b-1 then 2 else if i<m+b-1+s then 1 else 0):=by
  rw [threeTop,hAdd_row,rect_row,YoungDiagram.rowLen_transpose,short_height_at]
lemma threeMid_rows (m i:ℕ) : (threeMid m).rowLen i=3+(m-6)-i-(3-i):=middle_empty_rows .. 
lemma threeBottom_rows {s:ℕ} (b i:ℕ) (hs:1≤s) : (threeBottom b s).rowLen i=
   (3-i)+(if i=0 then b+s-1 else if i=1 then b else 0):=by
  rw [threeBottom,hAdd_row,staircase_rowLen,arm_row _ _ _ hs]

lemma cut_reassemble {m b s:ℕ} (hm:6≤m) (hs:1≤s):
    hAdd (hAdd (threeTop m b s) (threeMid m)) (threeBottom b s)=enlarged m b s (by omega) hs:=by
  apply eq_of_rows;intro i
  have E:(enlarged m b s (by omega) hs).rowLen i=(enlarged m b s (by omega) hs).colLen i:=by
    calc _=((enlarged m b s (by omega) hs).transpose).rowLen i:=by rw [enlarged_self_transpose]
         _=_:=YoungDiagram.rowLen_transpose ..
  rw [hAdd_row,hAdd_row,threeTop_rows,threeMid_rows,threeBottom_rows _ _ hs,E,enlarged_colLen]
  unfold enlargedHeight
  split_ifs <;>omega

lemma member_col (A:YoungDiagram) {a:ℕ} (x:a∈A.transpose.rowLens):
    ∃j,j<A.rowLen 0 ∧ A.colLen j=a:=by
  obtain ⟨j,lim,he⟩:=List.mem_iff_getElem.mp x
  exact ⟨j,by simpa only [YoungDiagram.length_rowLens,YoungDiagram.colLen_transpose] using lim,
    by simpa only [YoungDiagram.get_rowLens,YoungDiagram.rowLen_transpose] using he⟩

theorem three_ordered_columns {m b s:ℕ} (hm:6≤m) (hs:1≤s):
    let B:=threeTop m b s
    let C:=threeMid m
    let T:=threeBottom b s
    let E:=hAdd B C
    let A:=enlarged m b s (by omega) hs
    B.transpose.rowLens++C.transpose.rowLens=E.transpose.rowLens ∧
    E.transpose.rowLens++T.transpose.rowLens=A.transpose.rowLens ∧
    3=B.transpose.rowLens.length ∧ (∀j,E.transpose.rowLens.length≤j→A.colLen j≤3):=by
  dsimp only
  have topW:(threeTop m b s).rowLen 0=3:=by rw [threeTop_rows];split_ifs <;>omega
  have topMin:(threeTop m b s).rowLen (m-3)=3:=by rw [threeTop_rows];split_ifs <;>omega
  have midW:(threeMid m).rowLen 0=m-6:=by rw [threeMid_rows];omega
  have midStop:(threeMid m).rowLen (m-3)=0:=by rw [threeMid_rows];omega
  have midMin:(threeMid m).rowLen 2=m-6:=by rw [threeMid_rows];omega
  have botStop:(threeBottom b s).rowLen 3=0:=by rw [threeBottom_rows _ _ hs];simp
  have topLo (x:ℕ) (a:x∈(threeTop m b s).transpose.rowLens):m-3<x:=by
    obtain ⟨j,hj,rfl⟩:=member_col _ a
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [topMin];omega))
  have midBound (x:ℕ) (a:x∈(threeMid m).transpose.rowLens):3≤x ∧ x≤m-3:=by
    obtain ⟨j,hj,rfl⟩:=member_col _ a
    constructor
    · exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [midMin];omega))
    · by_contra! h
      have X:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h);rw [midStop] at X;omega
  have botBound (x:ℕ) (a:x∈(threeBottom b s).transpose.rowLens):x≤3:=by
    obtain ⟨j,_,rfl⟩:=member_col _ a
    by_contra! h
    have X:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h);rw [botStop] at X;omega
  have C:=hAdd_columns_ordered (threeTop m b s) (threeMid m)
    (fun x X y Y=>(midBound y Y).2.trans (topLo x X).le)
  refine ⟨C,?_,by rw [YoungDiagram.length_rowLens,YoungDiagram.colLen_transpose,topW],?_⟩
  · rw [←cut_reassemble hm hs]
    apply hAdd_columns_ordered
    intro x X y Y
    rw [←C] at X
    rcases List.mem_append.mp X with U|V
    · have h:=topLo _ U;have h':=botBound _ Y;omega
    · exact (botBound _ Y).trans (midBound _ V).1
  · intro j hj
    rw [YoungDiagram.length_rowLens,YoungDiagram.colLen_transpose,hAdd_row,topW,midW] at hj
    rw [enlarged_colLen]
    unfold enlargedHeight
    split_ifs <;>omega

#print axioms cut_reassemble
#print axioms three_ordered_columns
end
end KiwiLean.S0047.ColumnLR
