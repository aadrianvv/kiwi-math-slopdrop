import KiwiLean.S0047.EnlargedTwelveClosedCorner
import KiwiLean.S0047.EnlargedAdaptivePrefixBreak
import KiwiLean.S0047.EnlargedAdaptiveNumbers

/-! The first two depths have no remaining numeric failures. At depth
two the only obstruction to the uniform test is height one. Even the
weaker first-row cap of 27 rules this out by the corner identity. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram

private def thinCheck (r d : ℕ) : Bool :=
  let j := chosenDepth 12 d
  let S := boundCols 12 r d
  (List.range (S/j+1)).all fun q => decide (q < d) || numericQ 12 r d q

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem thin_table : ∀ i : Fin 20,
    thinCheck (i.val+1) 1 && thinCheck (i.val+1) 2 := by
  decide +kernel

theorem thin_numeric {μ : YoungDiagram} {r d : ℕ}
    (rp : 0 < r) (ru : r ≤ 20) (area : μ.card = 78+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (dp : 0 < d) (du : d ≤ 2)
    (prev : d = 1 ∨ μ.rowLen 0 ≤ 27)
    (head : rowPrefix μ.transpose (chosenDepth 12 d) ≤ boundCols 12 r d) :
    numericQ 12 r d (μ.colLen (chosenDepth 12 d-1)) = true := by
  have jp : 2 ≤ chosenDepth 12 d := by interval_cases d <;> decide
  have small : boundCols 12 r d < μ.card := by
    interval_cases d <;>
      simp only [boundCols,chosenDepth] <;> omega
  obtain ⟨q,_,eq,pos,mass,_⟩ := actual_prefix_break_at μ jp head small H N
  have qmin : d ≤ q := by
    obtain e|cap := prev
    · omega
    by_contra! h
    have d2 : d = 2 := by omega
    subst d
    have hq : μ.colLen 6 = 1 := by
      change q = μ.colLen 6 at eq
      omega
    have C := corner_equality μ 6
    rw [hq] at C
    change rowPrefix μ.transpose (6+1) ≤ 2*r+3+7*3 at head
    rw [rowPrefix_succ,rowLen_transpose,hq] at head
    have R : rowPrefix μ 1 = μ.rowLen 0 := by simp [rowPrefix]
    rw [R] at C
    omega
  have table := Bool.and_eq_true_iff.mp (thin_table ⟨r-1,by omega⟩)
  simp only [Nat.sub_add_cancel rp] at table
  have ok : thinCheck r d = true := by
    interval_cases d
    · exact table.1
    · exact table.2
  have le : q ≤ boundCols 12 r d / chosenDepth 12 d :=
    (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_comm ..).trans_le mass)
  have R := List.all_eq_true.mp ok q (List.mem_range.mpr (by omega))
  rw [← eq]
  simpa only [Bool.or_eq_true,decide_eq_true_eq,Nat.not_lt.mpr qmin,false_or] using R

#print axioms thin_numeric
end
end KiwiLean.S0047.TwelveResidual
