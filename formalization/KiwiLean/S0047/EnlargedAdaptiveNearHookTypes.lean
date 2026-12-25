import KiwiLean.S0047.EnlargedAdaptiveHookTypes
/-! Keep the unique height-two column of an almost-hook entirely in the
staircase residual. The complementary band is the same exact hook as
in the hook construction. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Cut Finset

private lemma near_eq_rows {α β:YoungDiagram} (h:∀i,α.rowLen i=β.rowLen i):α=β:=by
  apply SetLike.ext;rintro ⟨i,j⟩
  simp only [YoungDiagram.mem_iff_lt_rowLen,h]

def nearColumns (h z:ℕ):YoungDiagram:=columnShape (h::2::List.replicate z 1)
def nearJoin (a b u v:ℕ):List (ℕ×ℕ):=(a,b)::(2,0)::(List.replicate u (1,0)++List.replicate v (0,1))

lemma near_row_formula (h z i:ℕ) (H:2≤h):
    (nearColumns h z).rowLen i=if i=0 then z+2 else if i=1 then 2 else if i<h then 1 else 0:=by
  simp only [nearColumns,columnShape_rowLen,List.countP_cons,List.countP_replicate,decide_eq_true_eq]
  split_ifs <;>omega

lemma near_card (h z:ℕ): (nearColumns h z).card=h+2+z:=by
  simp [nearColumns,columnShape_card];omega

lemma literal_near {μ:YoungDiagram} (ht:3≤μ.colLen 0) (two:μ.rowLen 1=2) (one:μ.rowLen 2≤1):
    μ=nearColumns (μ.colLen 0) (μ.rowLen 0-2):=by
  apply near_eq_rows;intro i
  rw [near_row_formula _ _ _ (by omega)]
  split_ifs with z e above
  · subst i;have :=μ.rowLen_anti 0 1 (by decide);omega
  · simpa only [e] using two
  · have L:=μ.rowLen_anti 2 i (by omega)
    have P:0<μ.rowLen i:=YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr above)
    omega
  · exact rowLen_zero_of_height_le μ (by omega)

lemma near_join_rows (a b u v:ℕ) (ap:3≤a) (bp:0<b):
    inn (nearJoin a b u v)=nearColumns a u ∧ wt (nearJoin a b u v)=hookArms v (b-1) ∧
    out (nearJoin a b u v)=nearColumns (a+b) (u+v):=by
  refine ⟨?_,?_,?_⟩ <;>apply near_eq_rows <;>intro i <;>
    simp only [inn,wt,out,nearJoin,nearColumns,List.map_cons,List.map_append,List.map_replicate,columnShape_rowLen,
      List.countP_cons,List.countP_append,List.countP_replicate,hook_row_formula,decide_eq_true_eq] <;>
    split_ifs <;>omega

lemma near_regular (k h z:ℕ) (H:3≤h):RegularCyclicShape k (nearColumns h z):=by
  unfold RegularCyclicShape
  refine ⟨?_,?_,Or.inl ?_⟩ <;>rw [YoungDiagram.mem_iff_lt_rowLen,near_row_formula _ _ _ (by omega)] <;>
    split_ifs <;>omega
#print axioms literal_near
#print axioms near_join_rows
#print axioms near_regular
end
end KiwiLean.S0047.Marked
