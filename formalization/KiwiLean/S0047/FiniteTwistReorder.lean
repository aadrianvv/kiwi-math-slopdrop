import KiwiLean.S0047.FiniteTwistTransfer
import KiwiLean.S0047.FiniteTwistTable26

/-! The capacity slots can be reordered. In particular a spare
one-cell resource may be reserved against the second-longest row. -/
namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset
set_option maxHeartbeats 1500000

theorem Frame.reorder {μ : YoungDiagram} {i : Fin 55} {f : Frame}
    (good : f.Good i) (area : μ.card = i.val+10) (height : 7 ≤ μ.colLen 0)
    {x y : ℕ} {xs : List ℕ} (rows : μ.rowLens.Perm (x::y::xs)) (head : x = μ.rowLen 0) (h2 : 2 ≤ x)
    (top : f.upper.length < slimA x)
    (pass : Rank f.ds f.extra.sum x y xs) :
    Both (finiteSource i) μ := by
  let cap := slimCap x y xs
  let a := slimA x
  let b := slimB x
  let r := f.extra.sum
  let B := slimBottom (w:=xs.length) a b r
  let z := fun j => cap j-B j
  let ds := f.ds
  have C : r ≤ 4 ∧ ds.sum+(3+r) = i.val+10 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,s⟩ := good.1
    exact ⟨h,s⟩
  have fit : r ≤ xs.length := by
    have := rows.length_eq
    simp only [length_rowLens,List.length_cons] at this
    omega
  have xy : 0 < y := μ.pos_of_mem_rowLens _ (rows.mem_iff.mpr (by simp))
  have fitA : a ≤ x := by dsimp [a,slimA];split_ifs <;>omega
  have fitB : b ≤ y := by dsimp [b,slimB];split_ifs <;>omega
  have massAB : a+b = 3 := by dsimp [a,b,slimA,slimB];split_ifs <;>decide
  have tpos (j : Fin xs.length) : 0 < xs.get j := μ.pos_of_mem_rowLens _
    (rows.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (xs.get_mem j))))
  have capOK (j) : B j ≤ cap j := slim_bottom_fit r a b x y xs.get fitA fitB tpos j
  have capList : (List.ofFn cap).Perm μ.rowLens := by simpa [cap,slimCap,List.ofFn_succ] using rows.symm
  have bounded (j) : cap j ≤ x := by
    obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp (show cap j ∈ μ.rowLens by
      apply capList.mem_iff.mp;exact List.mem_ofFn.mpr ⟨j,rfl⟩)
    rw [get_rowLens] at hi'
    rw [←hi',head]
    exact μ.rowLen_anti 0 i (Nat.zero_le _)
  have massC : (∑j,cap j)=μ.card := by rw [←List.sum_ofFn,capList.sum_eq,sum_rowLens_eq_card]
  have massB : (∑j,B j)=3+r := by
    simp only [B,slimBottom,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,slim_short_mass fit]
    omega
  have added : (∑j,z j)+(∑j,B j)=∑j,cap j := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    exact Nat.sub_add_cancel (capOK j)
  have total : (∑j,z j) = ds.sum := by omega
  have rank (Q : Finset (Fin ds.length)) : (∑i∈Q,ds.get i) ≤ ∑j,min (z j) Q.card := by
    by_cases small : Q.card < x
    · have J := pass Q.card (List.mem_range.mpr small)
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      change _ ≤ min (x-slimA x) Q.card+(min (y-slimB x) Q.card+
        ∑j:Fin xs.length,min (xs.get j-slimShort r j) Q.card)
      exact (subset_exact_cut_bound ds Q).trans (by simpa only [Nat.min_comm,Nat.add_assoc] using J)
    have Z : ∀j,min (z j) Q.card=z j :=
      fun j=>min_eq_left ((Nat.sub_le _ _).trans ((bounded j).trans (by omega)))
    simp only [Z,total,←Demand.sum_get ds]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  obtain ⟨V,bits,H,all⟩ := exact_slot_colours z ds total.symm rank
  have why := Frame.realize good massAB fit top V bits H
  have eq : (fun j => blockLoad V 0 ds.length j+B j) = cap := by
    funext j
    rw [all]
    exact Nat.sub_add_cancel (capOK j)
  have E : layout cap = μ.transpose := by
    unfold layout
    rw [←original_columns μ.transpose,transpose_transpose]
    exact Marked.perm_shape capList
  change Both _ (layout (fun j => blockLoad V 0 ds.length j+B j)).transpose at why
  rwa [eq,E,transpose_transpose] at why

#print axioms Frame.reorder
end
end KiwiLean.S0047.FiniteCore.Twist
