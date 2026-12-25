import KiwiLean.R404.RingDyadicPacketBudget
/-! One finite induction step, separated for radius thresholds that are
chosen anew at each level after selecting the common mesh ratio. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Finset
open scoped BigOperators
theorem true_two_child_absorb (m:ℕ)(prev cur wire:ℕ→ℝ){B:ℝ}
    (old:(∑i∈range m,prev i)≤2*B)(ws:(∑i∈range (2*m),wire i)≤B)
    (child:∀i<2*m,cur i≤wire i+prev (i/2)/4):
    (∑i∈range (2*m),cur i)≤2*B:=by
  have low: (∑i∈range (2*m),cur i)≤(∑i∈range (2*m),wire i)+(2*(∑i∈range m,prev i))/4:=by
    calc
      _ ≤ ∑i∈range (2*m),(wire i+prev (i/2)/4):=sum_le_sum (fun i hi=>child i (mem_range.mp hi))
      _ = _:=by rw [sum_add_distrib,←sum_div,double_parent_sum m prev]
  linarith only [low,ws,old]
#print axioms true_two_child_absorb
end KiwiLean.R404.RingTransfer
