import KiwiLean.R418.TwoBank
import KiwiLean.R418.RobustCut
import KiwiLean.R418.MutualCutBridge
import Mathlib.Order.Interval.Finset.Fin

/-! Read any persistent change over a real parameter as arbitrarily large uniform
half-graphs: choose two fixed groups of pads and replace just one position of an
increasing word. The code only uses index order and genuine group transports. -/
namespace KiwiLean.R418
open Finset
variable {ι : Type*} [LinearOrder ι]

namespace UnaryCutBank
/-- The selected word, with `r` initial low pads and `n-r-1` final high pads. -/
def window {n : ℕ} (r : Fin n) (m : ℕ) (j : Fin m) : Fin n ↪o Fin (n+m+n) := by
  let idx (l : Fin n) : Fin (n+m+n) :=
    ⟨if l.val < r.val then l.val else if l.val=r.val then n+j.val else n+m+l.val,by split <;> (try split) <;> omega⟩
  refine .ofStrictMono idx ?_
  intro x y h
  have xy : x.val<y.val := h
  change (if x.val < r.val then x.val else if x.val=r.val then n+j.val else n+m+x.val)<
    (if y.val < r.val then y.val else if y.val=r.val then n+j.val else n+m+y.val)
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem index_low {n m : ℕ} (r:Fin n) (i j:Fin m) (l:Fin n) :
    (window r m j l).val<n+i.val+1 ↔ if j ≤ i then l ≤ r else l < r := by
  change (if l.val < r.val then l.val else if l.val=r.val then n+j.val else n+m+l.val)<n+i.val+1 ↔ _
  split_ifs <;> omega

/-- One complete bank per proposed cut. The resulting selected word has exactly `r`
left indices above the switch and `r+1` below it, all inside the prescribed sides. -/
theorem window_counts {n m : ℕ} (r:Fin n) (i j:Fin m) (L R:Set ι) (ds:Disjoint L R)
    (a b:Fin (n+m+n)↪oι) (sep:∀x y,a x<b y) (ha:∀x,a x∈L) (hb:∀x,b x∈R) :
    let p := (window r m j).trans (bankList a b sep (n+i.val+1))
    (∀l,p l∈L∪R) ∧ leftCount L p=if j ≤ i then r.val+1 else r.val := by
  classical
  let p := (window r m j).trans (bankList a b sep (n+i.val+1))
  have eval (l : Fin n) : p l=if (window r m j l).val<n+i.val+1 then a (window r m j l) else b (window r m j l) := rfl
  refine ⟨fun l=>?_,?_⟩
  · change p l∈L∪R
    rw [eval]; split <;> first | exact Or.inl (ha _) | exact Or.inr (hb _)
  · have side (l:Fin n) : p l∈L ↔ (if j ≤ i then l ≤ r else l < r) := by
      rw [eval,←index_low]
      split <;> rename_i z
      · exact iff_of_true (ha _) z
      · exact iff_of_false (fun h=>Set.disjoint_left.mp ds h (hb _)) z
    change leftCount L p=_
    rw [←card_leftSlots]
    by_cases h : j ≤ i
    · have eq : leftSlots L p=Iic r := by ext l; rw [mem_leftSlots,side,ite_eq_left h,mem_Iic]
      rw [eq,Fin.card_Iic,ite_eq_left h]
    · have eq : leftSlots L p=Iio r := by ext l; rw [mem_leftSlots,side,ite_eq_right h,mem_Iio]
      rw [eq,Fin.card_Iio,ite_eq_right h]

#print axioms window_counts
end UnaryCutBank
end KiwiLean.R418
