import KiwiLean.S0047.EnlargedTwistedSlimPalette
import KiwiLean.S0047.EnlargedTwistedSlimColours
import KiwiLean.S0047.EnlargedColumnSource
/-! Place the three cyclic boxes and all r short-arm labels into distinct
eligible columns of the desired transpose. The remaining coloured cells
are an actual total assignment on those exact indexed columns. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

def slimA (K:ℕ):ℕ:=if K=2 then 2 else 3
def slimB (K:ℕ):ℕ:=if K=2 then 1 else 0
def slimCap (x y:ℕ) (xs:List ℕ):Fin (xs.length+2)→ℕ:=Fin.cases x (Fin.cases y xs.get)

theorem slim_cap_eq (μ:YoungDiagram) {x y:ℕ} (xs:List ℕ) (h:μ.rowLens=x::y::xs):
    layout (slimCap x y xs)=μ.transpose:=by
  change columnShape (List.ofFn (slimCap x y xs))=_
  rw [←original_columns μ.transpose,YoungDiagram.transpose_transpose,h]
  simp [slimCap,List.ofFn_succ]

theorem slim_true_allocation {m r x y:ℕ} (μ:YoungDiagram) (xs:List ℕ)
    (hm:22≤m) (R:2*r≤3*m+4) (area:μ.card=(staircase m).card+2*r)
    (h2:2≤x) (h5:x≤5) (rows:μ.rowLens=x::y::xs) (head:x=μ.rowLen 0):
    let B:=slimBottom (w:=xs.length) (slimA x) (slimB x) r
    let ds:=slimPalette x m r
    r≤xs.length ∧ ∃V:ℕ→Fin (xs.length+2)→ℕ,(∀c j,V c j≤1) ∧ Counts V 0 ds ∧
        ∀j,blockLoad V 0 ds.length j+B j=slimCap x y xs j:=by
  let cap:=slimCap x y xs
  let a:=slimA x;let b:=slimB x
  let B:=slimBottom (w:=xs.length) a b r
  let z:=fun j=>cap j-B j
  let ds:=slimPalette x m r
  have K:=slim_slot_count μ hm R area (head ▸ h5)
  rw [rows] at K
  simp only [List.length_cons] at K
  have fit:r≤xs.length:=by omega
  have xy:0<y:=μ.pos_of_mem_rowLens _ (by simp [rows])
  have fitA:a≤x:=by dsimp [a,slimA];split_ifs <;>omega
  have fitB:b≤y:=by dsimp [b,slimB];split_ifs <;>omega
  have massAB:a+b=3:=by dsimp [a,b,slimA,slimB];split_ifs <;>decide
  have tpos(j:Fin xs.length):0<xs.get j:=μ.pos_of_mem_rowLens _
    (by rw [rows];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (xs.get_mem j)))
  have capOK(j):B j≤cap j:=slim_bottom_fit r a b x y xs.get fitA fitB tpos j
  have capList:List.ofFn cap=μ.rowLens:=by simp [cap,slimCap,List.ofFn_succ,rows]
  have bounded(j):cap j≤x:=by
    obtain ⟨i,hi,hi'⟩:=List.mem_iff_getElem.mp (show cap j∈μ.rowLens by rw [←capList];exact List.mem_ofFn.mpr ⟨j,rfl⟩)
    rw [YoungDiagram.get_rowLens] at hi'
    rw [←hi',head]
    exact μ.rowLen_anti 0 i (Nat.zero_le _)
  have massC:(∑j,cap j)=μ.card:=by rw [←List.sum_ofFn,capList,μ.sum_rowLens_eq_card]
  have massB:(∑j,B j)=3+r:=by
    simp only [B,slimBottom,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,slim_short_mass fit]
    omega
  have added:(∑j,z j)+(∑j,B j)=∑j,cap j:=by
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro j _;exact Nat.sub_add_cancel (capOK j)
  have M:(∑j,z j)=(staircase m).card+r-3:=by rw [massC,area,massB] at added;omega
  obtain ⟨total,dense⟩:=slim_palette_budget hm R h5
  obtain ⟨V,bits,C,all⟩:=uniform_slot_colours (K:=x) (by omega) z ds (total.trans M.symm)
    (fun j=>(Nat.sub_le _ _).trans (bounded j)) (fun v hv=>(dense v hv).trans_eq total.symm)
  exact ⟨fit,V,bits,C,fun j=> (congrArg (·+B j) (all j)).trans (Nat.sub_add_cancel (capOK j))⟩
#print axioms slim_true_allocation
end
end KiwiLean.S0047.ColumnLR
