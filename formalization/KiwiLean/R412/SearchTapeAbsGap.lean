import KiwiLean.R412.SearchCircuitOps
import KiwiLean.R412.SearchTapeAffine

/-! A signed difference and absolute value, including both paid reads. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
def absGapFee (w k:ℕ) := k+k+qUnit w+(4+5*(3*w+2)+2)+5

def absoluteGap (a b:Fraction×ℕ) :=
  let v:=minusQ a.1 b.1;let q:=absoluteQ v.1;(q.1,a.2+b.2+v.2+q.2+5)

theorem absoluteGap_spec (a b:Fraction×ℕ) (A:a.1.valid) (B:b.1.valid) :
    (absoluteGap a b).1.valid ∧ (absoluteGap a b).1.read=|a.1.read-b.1.read| := by
  let v:=minusQ a.1 b.1
  obtain ⟨eq,_,V⟩:=absoluteQ_read (a:=v.1) (addQ_valid ..)
  exact ⟨V,eq.trans (congrArg (fun q:ℚ=>|q|) (minusQ_read A B))⟩

theorem absoluteGap_fee (a b:Fraction×ℕ) (w k:ℕ) (A:a.1.width≤w ∧ a.2≤k)
    (B:b.1.width≤w ∧ b.2≤k) :
    (absoluteGap a b).1.width≤3*w+2 ∧ (absoluteGap a b).2≤absGapFee w k := by
  let d:=minusQ a.1 b.1
  have W:d.1.width≤3*w+2:=raw_sum_width A.1 (show (flipQ b.1).width≤w from B.1)
  have K:d.2≤qUnit w:=addQ_work a.1 (flipQ b.1) A.1 B.1
  have J:=(absoluteQ_read (a:=d.1) (addQ_valid ..)).2.1
  have T:=nonposQ_work d.1
  change (nonposQ d.1).2≤4+5*d.1.width at T
  have T':(absoluteQ d.1).2≤4+5*(3*w+2)+2 := (Nat.add_le_add_right T 2).trans (by omega)
  exact ⟨J ▸ W,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add A.2 B.2) K) T') 5⟩

#print axioms absoluteGap_spec
#print axioms absoluteGap_fee
end KiwiLean.R412.BitWork
