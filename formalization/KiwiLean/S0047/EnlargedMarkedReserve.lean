import KiwiLean.S0047.SignedShapeSemigroup
import KiwiLean.S0047.EnlargedStaircaseResidue
import KiwiLean.S0047.EnlargedColumnLR
import Mathlib.Data.List.Perm.Basic

/-! A band chosen in a sorted reduced Young diagram is put back on precisely the
original columns. The staircase differences keep the reserved heights three
and two, even when removing them changed column order or produced zero columns. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR Shape

lemma perm_shape {u v:List ℕ} (p:u.Perm v):columnShape u=columnShape v:=by
  apply eq_of_rows;intro i;simp only [columnShape_rowLen];exact p.countP_eq _

lemma true_columns (μ:YoungDiagram):(List.range (μ.rowLen 0)).map μ.colLen=μ.transpose.rowLens:=by
  unfold YoungDiagram.rowLens
  rw [YoungDiagram.colLen_transpose]
  apply List.map_congr_left;intro i _
  exact (μ.rowLen_transpose i).symm

lemma col_zero_after (μ:YoungDiagram) (i:ℕ) (H : μ.rowLen 0 ≤ i):μ.colLen i=0:=by
  by_contra! k
  have E:(0,i)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero k)
  exact Nat.not_lt_of_ge H (YoungDiagram.mem_iff_lt_rowLen.mp E)

lemma zero_tail_shape (z:List ℕ) (l:List ℕ) :
    columnShape (l++z.map (fun _=>0))=columnShape l:=by
  apply eq_of_rows;intro i;simp only [columnShape_rowLen,List.countP_append]
  suffices (z.map (fun _=>0)).countP (fun n=>decide (i<n))=0 by omega
  apply List.countP_eq_zero.mpr
  intro n hn
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hn;simp

lemma padded_shape (s:YoungDiagram) (w:ℕ) (hw:s.rowLen 0≤w):
  columnShape ((List.range w).map s.colLen)=s:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hw
  rw [List.range_add,List.map_append,List.map_map,true_columns]
  have z:(List.range k).map (s.colLen ∘ (s.rowLen 0+·))=(List.range k).map (fun _=>0):=by
    apply List.map_congr_left;intro i _
    exact col_zero_after s (s.rowLen 0+i) (Nat.le_add_right _ _)
  rw [z,zero_tail_shape,original_columns]

lemma sub_col {s t:YoungDiagram} (H:s≤t) (j:ℕ):s.colLen j≤t.colLen j:=by
  by_contra! hh
  have E:(t.colLen j,j)∈s:=YoungDiagram.mem_iff_lt_colLen.mpr hh
  exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (H E))

lemma sub_width {s t:YoungDiagram} (H:s≤t):s.rowLen 0≤t.rowLen 0:=by
  by_contra! hh
  have E:(0,t.rowLen 0)∈s:=YoungDiagram.mem_iff_lt_rowLen.mpr hh
  exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (H E))

theorem replace_sorted_subdiagram (v:List ℕ) (s:YoungDiagram) (H:s≤columnShape v):
    ∃ B:List (ℕ×ℕ),B.map Prod.fst=v ∧ columnShape (B.map Prod.snd)=s ∧ ∀b∈B,b.2≤b.1:=by
  let t:=columnShape v
  let w:=t.rowLen 0
  let l:=(List.range w).map fun i=>(t.colLen i,s.colLen i)
  let z:=v.filter fun a=>!(decide (0<a))
  let V:=l++z.map fun x=>(x,0)
  have f:l.map Prod.fst=t.transpose.rowLens:=by simpa only [l,List.map_map,Function.comp_def,w] using true_columns t
  have g:l.map Prod.snd=(List.range w).map s.colLen:=by simp [l,List.map_map,Function.comp_def]
  have pos:(v.filter (fun a=>0<a)).Perm t.transpose.rowLens:=by rw [show t=columnShape v from rfl,columnShape_cols];exact positiveSorted_perm _
  have P:v.Perm (V.map Prod.fst):=by
    have V0:V.map Prod.fst=t.transpose.rowLens++z:=by simp [V,List.map_map,Function.comp_def,f]
    rw [V0]
    exact (List.filter_append_perm (fun a:ℕ=>decide (0<a)) v).symm.trans (pos.append_right z)
  obtain ⟨B,hB,p⟩:∃B:List (ℕ×ℕ),v=B.map Prod.fst ∧ B.Perm V:=
    (congrFun (congrFun (List.eq_map_comp_perm (fun b:ℕ×ℕ=>b.1)) v) V).mpr P
  refine ⟨B,hB.symm,?_,?_⟩
  · rw [perm_shape (p.map Prod.snd)]
    have V1:V.map Prod.snd=(List.range w).map s.colLen++z.map (fun _=>0):=by simp [V,List.map_map,Function.comp_def,g]
    rw [V1,zero_tail_shape];exact padded_shape _ _ (sub_width H)
  · intro b hb
    rcases List.mem_append.mp (p.mem_iff.mp hb) with hl|hz
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp hl;exact sub_col H _
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz;exact Nat.zero_le _

def difference (z:ℕ×ℕ):ℕ×ℕ:=(z.1-z.2,z.2)

lemma rejoin_difference (B:List (ℕ×ℕ)) (up:∀j∈B,j.2≤j.1):
    (B.map difference).map (fun z=>z.1+z.2)=B.map Prod.fst:=by
  simp only [List.map_map];apply List.map_congr_left;intro j hj
  exact Nat.sub_add_cancel (up j hj)

theorem reserved_band_columns (k x y:ℕ) (t:List ℕ) (s:YoungDiagram)
    (H:s≤columnShape (x::y::t)):
    ∃L:List (ℕ×ℕ), wt L=s ∧ out L=columnShape ((x+3)::(y+2)::t) ∧ Cut.RegularCyclicShape k (inn L):=by
  obtain ⟨B,f,g,up⟩:=replace_sorted_subdiagram _ s H
  rcases B with _|⟨a,B⟩
  · simp at f
  rcases B with _|⟨b,B⟩
  · simp at f
  have F: a.1=x ∧ b.1=y ∧ B.map Prod.fst=t:=by simpa using f
  let l:=B.map difference
  let L:=(a.1-a.2+3,a.2)::(b.1-b.2+2,b.2)::l
  have A:=up a (by simp)
  have E:=up b (by simp)
  have R:=rejoin_difference B (fun j hj=>up j (by simp [hj]))
  refine ⟨L,?_,?_,?_⟩
  · change columnShape (L.map Prod.snd)=_
    simpa [L,l,List.map_map,Function.comp_def,difference] using g
  · change columnShape ((a.1-a.2+3+a.2)::(b.1-b.2+2+b.2)::((B.map difference).map (fun z=>z.1+z.2)))=_
    rw [R,F.2.2,show a.1-a.2+3+a.2=x+3 by omega,show b.1-b.2+2+b.2=y+2 by omega]
  · have two:2≤(inn L).rowLen 1:=by
      simp only [inn,L,List.map_cons,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
      split_ifs <;>omega
    have third:0<(inn L).rowLen 2:=by
      simp only [inn,L,List.map_cons,columnShape_rowLen,List.countP_cons,decide_eq_true_eq]
      split_ifs <;>omega
    have first:=(inn L).rowLen_anti 0 1 (by decide)
    exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr third,YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),
      Or.inl (YoungDiagram.mem_iff_lt_rowLen.mpr two)⟩

#print axioms reserved_band_columns
end
end KiwiLean.S0047.Marked

