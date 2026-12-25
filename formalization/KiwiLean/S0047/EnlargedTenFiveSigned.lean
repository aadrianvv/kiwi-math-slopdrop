import KiwiLean.S0047.EnlargedTenFiveColumns
import KiwiLean.S0047.EnlargedShortSignedColumns

/-! The two-row corner with sixth column of height four or five gives
actual signed support. Use the first five columns and place the
odd deletion and the short loads entirely in the remaining tail. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail Greedy Shape Shape.ArmPacket

set_option maxHeartbeats 600000 in
theorem five_signed {r : ℕ} {μ : YoungDiagram}
    (eight : Cut.CyclicRegularLevel 8) (seeds : ShortArmSeeds)
    (rp : 5 ≤ r) (ru : r ≤ 17) (size : μ.card = 55+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (head : rowPrefix μ.transpose 5 ≤ 2*r+13)
    (qp : 4 ≤ μ.colLen 5) (qu : μ.colLen 5 ≤ 5) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨p,u,eq,_,_,_,_,_,floor,check⟩ :=
    actual_prefix_break_at μ (by decide : 2 ≤ 5) head (by omega) H N
  obtain ⟨a,b,mid,E,len,one,two⟩ := check 0 (Or.inl rfl)
  simp only [ite_true,List.append_nil] at E
  let pre := a::b::mid
  change μ.transpose.rowLens.take 5 = pre at E
  let raw := μ.transpose.rowLens.drop 5
  let xs := skipColumn raw (paritySkip r)
  let z := deleted r raw
  let q := μ.colLen 5
  have full : pre++raw = μ.transpose.rowLens := by rw [←E];exact List.take_append_drop ..
  have total : pre.sum+raw.sum = 55+2*r := by
    rw [←List.sum_append,full,sum_rowLens_eq_card,card_transpose,size]
  have area : pre.sum ≤ 2*r+13 := by rw [←E,sum_take_rows];exact head
  have cap : ∀ i ∈ raw, i ≤ q := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_drop_iff_getElem.mp hi
    rw [get_rowLens,rowLen_transpose]
    exact μ.colLen_anti _ _ (by omega)
  have ord : raw.Pairwise (· ≥ ·) :=
    μ.transpose.rowLens_sorted.pairwise.sublist (List.drop_sublist 5 _)
  have ordered : xs.Pairwise (· ≥ ·) := by
    unfold xs skipColumn paritySkip
    split
    · exact ord.sublist (List.eraseIdx_sublist ..)
    · exact ord
  have parity : xs.sum + z = raw.sum := parity_mass r raw
  obtain ⟨cost,price,xc⟩ := Medium.deleted_cost r raw cap
  change z ≤ q at cost
  change z ≤ r%2*q at price
  have paid : z ≤ r%2*5 := price.trans (Nat.mul_le_mul_left _ qu)
  have zp : r%2 ≤ z := by
    by_cases odd : r%2 = 1
    · cases e : raw with
      | nil => rw [e,List.sum_nil] at total;omega
      | cons h t =>
        have A := μ.transpose.pos_of_mem_rowLens h
          (by rw [←full];exact List.mem_append_right _ (by rw [e];simp))
        simp only [z,e,deleted,odd,ite_true,List.headD_cons];omega
    · omega
  have bound : q ≤ p := by rw [eq];exact μ.colLen_anti _ _ (by decide)
  rw [E] at floor
  unfold pre at floor
  have ap : 4 ≤ a := qp.trans (bound.trans (floor _ (by simp)))
  have bp : q ≤ b := bound.trans (floor _ (by simp))
  obtain ⟨ys,F,M,U,P,W⟩ := five_loaded ru ordered
    (fun i hi => (xc i hi).trans qu) (by omega)
  obtain ⟨rem,rc⟩ := remain_data F q xc
  change (remain xs ys).sum + ys.sum = xs.sum at rem
  let B := 31+r%2-z
  have pay : B+5+z = 36+r%2 := by unfold B;omega
  have tally : B+(Demand.palette 10 8 r).sum =
      ((a-3)::(b-2)::mid).sum+(remain xs ys).sum := by
    have base : ((a-3)::(b-2)::mid).sum+5 = pre.sum := by simp only [pre,List.sum_cons];omega
    rw [Demand.palette,List.sum_append,Demand.four_sum]
    change B+(0+(19+r-r%2)) = _
    omega
  have extra (h : a ≤ 6) : 25+2*r-r-r%2*5 ≤ (remain xs ys).sum := by
    have A := prefix_weight_antitone μ.transpose 1 5 (by decide)
    rw [←sum_take_rows,←sum_take_rows,←full] at A
    have L : (pre++raw).take 5 = pre := List.take_left' (by simp [pre,len])
    rw [L] at A
    change 1*pre.sum ≤ 5*(a+0) at A
    omega
  exact ColumnLR.signed_short_columns μ (by decide : 10 ≤ 10) (by decide) (by decide)
    eight seeds mid raw ys one two full (by rw [staircase_card];exact pay) zp F M U P
    (five_cuts rp ru ap qp qu bp len (fun i hi => qp.trans (bound.trans (floor _ (by simp [hi]))))
      W rc (by change 42-r-r%2*5 ≤ (remain xs ys).sum;omega) extra tally)

#print axioms five_signed
end
end KiwiLean.S0047.TenWide
