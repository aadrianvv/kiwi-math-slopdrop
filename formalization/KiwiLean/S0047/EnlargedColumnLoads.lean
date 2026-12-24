import KiwiLean.S0047.EnlargedLiteralBottomColumns
import KiwiLean.S0047.TwoRowShapeGeometry
import KiwiLean.S0047.EnlargedDemandPalette

/-! Literal target columns and their color blocks. Splitting a palette cannot
change a label by sorting the pieces independently: each LR update adds its
load to the *same* numbered original column. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

def layout {w:ℕ} (a:Fin w→ℕ):YoungDiagram:=columnShape (List.ofFn a)
def joint {w:ℕ} (a b:Fin w→ℕ):List (ℕ×ℕ):=List.ofFn fun i=>(a i,b i)
@[simp] theorem joint_left {w:ℕ} (a b:Fin w→ℕ):inn (joint a b)=layout a:=by simp [inn,joint,layout,List.map_ofFn,Function.comp_def]
@[simp] theorem joint_right {w:ℕ} (a b:Fin w→ℕ):wt (joint a b)=layout b:=by simp [wt,joint,layout,List.map_ofFn,Function.comp_def]
@[simp] theorem joint_out {w:ℕ} (a b:Fin w→ℕ):out (joint a b)=layout (fun i=>a i+b i):=by simp [out,joint,layout,List.map_ofFn,Function.comp_def]
@[simp] theorem layout_size {w:ℕ} (a:Fin w→ℕ):(layout a).card=∑i,a i:=by rw [layout,columnShape_card,List.sum_ofFn]
theorem layout_height {w h:ℕ} (a:Fin w→ℕ) (H:∀j,a j≤h):(layout a).colLen 0≤h:=by
  apply columnShape_height
  intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx
  exact H j
theorem layout_odd {w:ℕ} (a:Fin w→ℕ) (H:∃j,a j%2=1):∃i,(layout a).colLen i%2=1:=by
  obtain ⟨j,hj⟩:=H
  have P:0<a j:=by omega
  have A:a j∈(layout a).transpose.rowLens:=by
    rw [layout,columnShape_cols];apply (positiveSorted_perm _).mem_iff.mp
    apply List.mem_filter.mpr
    exact ⟨List.mem_ofFn.mpr ⟨j,rfl⟩,by simp [P]⟩
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp A
  rw [YoungDiagram.get_rowLens,YoungDiagram.rowLen_transpose] at he
  exact ⟨i,he.symm ▸ hj⟩

theorem hAdd_bounded {D:ℕ} {a b:YoungDiagram} (A:a.colLen 0≤D) (B:b.colLen 0≤D):(hAdd a b).colLen 0≤D:=by
  have stop (d:YoungDiagram) (H:d.colLen 0≤D):d.rowLen D=0:=by
    by_contra! h
    have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (show 0<d.rowLen D by omega));omega
  by_contra! h
  have g:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
  rw [hAdd_row,stop a A,stop b B] at g;omega

lemma height_one_list (ys:List ℕ) (H:∀y∈ys,y≤1):columnShape ys=rect 1 ys.sum:=by
  apply eq_of_rows;intro i
  rw [columnShape_rowLen,rect_row]
  induction ys with
  | nil=>simp
  | cons y ys ih=>
    have lim:=H y (by simp)
    have E:=ih (fun u h=>H u (List.mem_cons_of_mem _ h))
    simp only [List.countP_cons,decide_eq_true_eq,List.sum_cons,E]
    split_ifs <;>omega

theorem layout_ones {w:ℕ} (d:Fin w→ℕ) (L:∀j,d j≤1):layout d=rect 1 (∑j,d j):=by
  rw [layout,height_one_list,List.sum_ofFn]
  intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact L j

def blockLoad {w:ℕ} (V:ℕ→Fin w→ℕ) (a c:ℕ) (j:Fin w):ℕ:=∑i∈range c,V (a+i) j
lemma block_mass {w:ℕ} (V:ℕ→Fin w→ℕ) (a c:ℕ):
    (∑j,blockLoad V a c j)=∑i∈range c,∑j,V (a+i) j:=by
  unfold blockLoad;rw [Finset.sum_comm]
lemma block_bounded {w:ℕ} (V:ℕ→Fin w→ℕ) (a c:ℕ) (H:∀i j,V i j≤1) (j:Fin w):
    blockLoad V a c j≤c:=by
  calc blockLoad V a c j≤∑_i∈range c,(1:ℕ):=Finset.sum_le_sum (fun i _=>H (a+i) j)
       _ = c:=by simp
lemma block_append {w:ℕ} (V:ℕ→Fin w→ℕ) (a c d:ℕ) (j:Fin w):
    blockLoad V a (c+d) j=blockLoad V a c j+blockLoad V (a+c) d j:=by
  simp only [blockLoad,Finset.sum_range_add,Nat.add_assoc]
#print axioms block_mass
#print axioms layout_ones
end
end KiwiLean.S0047.ColumnLR

