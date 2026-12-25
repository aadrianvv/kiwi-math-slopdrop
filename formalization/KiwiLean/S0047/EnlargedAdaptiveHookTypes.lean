import KiwiLean.S0047.EnlargedColumnLR
import KiwiLean.S0047.SignedHookGeometry
import KiwiLean.S0047.EnlargedBandSrcCapacityCapacity
/-! An actual hook has only one tall column. Giving a prescribed part
of that column and separate singleton columns to each packet makes the
complementary LR types themselves hooks, with completely explicit arms. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Cut Finset
open scoped BigOperators

lemma hook_row_formula (w h i:ℕ):
    (hookArms w h).rowLen i=if i=0 then w+1 else if i≤h then 1 else 0:=by
  by_cases z:i=0
  · subst i;simp [hookArms_width]
  · have eq(j:ℕ):j<(hookArms w h).rowLen i ↔ (i≤h ∧ j=0):=by
      rw [←YoungDiagram.mem_iff_lt_rowLen,mem_hookArms];omega
    have H:=eq 0;have J:=eq 1
    split_ifs <;>omega

def hookJoin (a b u v:ℕ):List (ℕ×ℕ):=(a,b)::(List.replicate u (1,0)++List.replicate v (0,1))

private lemma hook_ext {α β:YoungDiagram} (h:∀i,α.rowLen i=β.rowLen i):α=β:=by
  apply SetLike.ext;rintro ⟨i,j⟩
  simp only [YoungDiagram.mem_iff_lt_rowLen,h]

lemma hook_join_rows (a b u v:ℕ) (ap:0<a) (bp:0<b):
    inn (hookJoin a b u v)=hookArms u (a-1) ∧ wt (hookJoin a b u v)=hookArms v (b-1) ∧
    out (hookJoin a b u v)=hookArms (u+v) (a+b-1):=by
  refine ⟨?_,?_,?_⟩ <;>apply hook_ext <;>intro i <;>
    simp only [inn,wt,out,hookJoin,List.map_cons,List.map_append,List.map_replicate,columnShape_rowLen,
      List.countP_cons,List.countP_append,List.countP_replicate,hook_row_formula,decide_eq_true_eq] <;>
    split_ifs <;> omega

lemma hook_band_prefix (w h d:ℕ) (dp:0<d) (dd:d≤h+1):
    rowPrefix (hookArms w h) d=w+d:=by
  obtain ⟨t,E⟩:=Nat.exists_eq_add_of_le (by omega:1≤d)
  subst d
  induction t with
  | zero=>simp [rowPrefix,hookArms_width]
  | succ t ih=>
    rw [show 1+(t+1)=(1+t)+1 by omega,rowPrefix_succ,ih (by omega) (by omega),hook_row_formula]
    split_ifs <;>omega

lemma hook_band_exact (k d r:ℕ) (dp:0<d) (dk:d≤k):
    let H:=hookArms (k-d) (d+2*r-1)
    H.card=k+2*r ∧ rowPrefix H d=k ∧ bandCapacity H d 1=r:=by
  change _ ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hookArms_card];omega
  · rw [hook_band_prefix _ _ _ dp (by omega)];omega
  · simp only [bandCapacity,sum_range_one,hookArms_height];omega

#print axioms hook_join_rows
#print axioms hook_band_exact
end
end KiwiLean.S0047.Marked
