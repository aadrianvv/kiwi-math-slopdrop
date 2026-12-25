import KiwiLean.S0047.EnlargedAdaptiveArea
import KiwiLean.S0047.EnlargedAdaptiveCapacity
/-! A sharper integer exclusion at the last actual leading column, and
an exact zero-loss criterion for the two reserved columns. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail.Greedy

lemma row_growth {μ:YoungDiagram} {a A:ℕ} (pos:0<a) (cut:rowPrefix μ a≤A) (q:ℕ):
    rowPrefix μ q≤A+(q-a)*(A/a):=by
  by_cases near:q≤a
  · have := (rowPrefix_mono μ near).trans cut;omega
  have width:μ.rowLen a≤A/a:=(Nat.le_div_iff_mul_le pos).mpr (by
    simpa only [Nat.mul_comm (μ.rowLen a) a] using (last_row_bound μ a).trans cut)
  have big:a≤q:=by omega
  clear near
  induction q,big using Nat.le_induction with
  | base=>simpa using cut
  | succ q aq ih=>
    have step:μ.rowLen q≤A/a:=(μ.rowLen_anti a q aq).trans width
    rw [rowPrefix_succ,show q+1-a=(q-a)+1 by omega,Nat.add_one_mul];omega

theorem exact_corner_budget {μ:YoungDiagram} {a A j S:ℕ} (apos:0<a) (jpos:0<j)
    (cut:rowPrefix μ a≤A) (head:rowPrefix μ.transpose j≤S):
    let q:=μ.colLen (j-1); μ.card+j*q≤S+A+(q-a)*(A/a):=by
  cases j with
  | zero=>omega
  | succ k=>
    simp only [Nat.add_sub_cancel]
    have E:=corner_equality μ k
    have H:=row_growth apos cut (μ.colLen k)
    rw [rowPrefix_succ,YoungDiagram.rowLen_transpose] at head
    rw [Nat.add_one_mul,Nat.mul_comm k (μ.colLen k)];omega

theorem reserve_zero_loss {x y d:ℕ} (X:d≤x) (Y:d≤y) (v:List ℕ):
    rowPrefix (columnShape ((x+3)::(y+2)::v)) d=rowPrefix (columnShape (x::y::v)) d:=by
  simp only [rowsum_columns,List.map_cons,List.sum_cons,Nat.min_def];split_ifs <;>omega

#print axioms row_growth
#print axioms exact_corner_budget
#print axioms reserve_zero_loss
end
end KiwiLean.S0047.Marked
