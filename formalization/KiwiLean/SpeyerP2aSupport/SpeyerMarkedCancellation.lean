module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.Speyer

/-- Inserting the mark at any of its possible positions in one old
order replaces one denominator factor by a difference of reciprocals. -/
noncomputable def insertionWeight (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then -f 1 else if i = n then f n else f i - f (i+1)

theorem insertion_before_pivot {n j : ℕ} (_hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n)
    (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range j, insertionWeight n f i) = -f j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  induction k with
  | zero => simp [insertionWeight]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih (by omega) (by omega),insertionWeight]
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    ring

theorem insertion_middle {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n)
    (f : ℕ → ℝ) :
    (∑ i ∈ Finset.Ico j n, insertionWeight n f i) = f j - f n := by
  have H := Finset.sum_range_add_sum_Ico (insertionWeight n f) hjn
  rw [insertion_before_pivot hn hj hjn,insertion_before_pivot hn hn le_rfl] at H
  linarith

/-- The cancellation of the three grouped localization terms for a
marked element with interior pivot. No inequality or numerical test
is used. -/
theorem marked_grouped_cancellation (w t q A B h b : ℝ)
    (ht : w ≠ t) (hq : w ≠ q) :
    -(t*(A-w*B)*(h+t*b))/(w-t) +
      w*(A-t*B)*(h+w*b)*((1/(w-t))-(1/(w-q))) +
      (w*(A-t*B)*(h+q*b))/(w-q) = A*(h+t*b) := by
  field_simp [sub_ne_zero.mpr ht,sub_ne_zero.mpr hq]
  ring

theorem marked_grouped_terminal (w t A B H : ℝ) (ht : w ≠ t) :
    -(t*(A-w*B)*H)/(w-t) + w*(A-t*B)*H/(w-t) = A*H := by
  field_simp [sub_ne_zero.mpr ht]
  ring

/-- The actual insertion sum in one old order, retaining the terminal
case rather than applying the interior formula with undefined data. -/
theorem marked_one_order_sum {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hjn : j ≤ n)
    (w A B h b H : ℝ) (a : ℕ → ℝ) (ht : w ≠ a j) (hq : w ≠ a n) :
    let t := a j
    let q := a n
    let f (i : ℕ) := 1/(w-a i)
    let Ht := if j < n then h+t*b else H
    (∑ i ∈ Finset.range (n+1), insertionWeight n f i *
      (if i < j then t*(A-w*B)*Ht else if i < n then
          w*(A-t*B)*(h+w*b) else w*(A-t*B)*(if j<n then h+q*b else H))) = A*Ht := by
  classical
  let t := a j
  let q := a n
  let f (i : ℕ) := 1/(w-a i)
  let Ht := if j < n then h+t*b else H
  let C (i : ℕ) := if i < j then t*(A-w*B)*Ht else if i < n then
          w*(A-t*B)*(h+w*b) else w*(A-t*B)*(if j<n then h+q*b else H)
  change (∑ i ∈ Finset.range (n+1), insertionWeight n f i * C i) = A*Ht
  rw [Finset.sum_range_succ]
  rw [← Finset.sum_range_add_sum_Ico (fun i => insertionWeight n f i * C i) hjn]
  have hLeft : (∑ i ∈ Finset.range j, insertionWeight n f i * C i) =
      (-f j)*(t*(A-w*B)*Ht) := by
    have hC : ∀ i ∈ Finset.range j, C i = t*(A-w*B)*Ht := fun i hi =>
      ite_eq_left (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl (fun i hi => congrArg (fun x => insertionWeight n f i*x) (hC i hi)),
      ← Finset.sum_mul,insertion_before_pivot hn hj hjn]
  have hMid : (∑ i ∈ Finset.Ico j n, insertionWeight n f i * C i) =
      (f j-f n)*(w*(A-t*B)*(h+w*b)) := by
    have hC : ∀ i ∈ Finset.Ico j n, C i = w*(A-t*B)*(h+w*b) := by
      intro i hi
      obtain ⟨hi,hni⟩ := Finset.mem_Ico.mp hi
      dsimp only [C]
      rw [ite_eq_right (not_lt.mpr hi),ite_eq_left hni]
    rw [Finset.sum_congr rfl (fun i hi => congrArg (fun x => insertionWeight n f i*x) (hC i hi)),
      ← Finset.sum_mul,insertion_middle hn hj hjn]
  have hEnd : C n = w*(A-t*B)*(if j<n then h+q*b else H) := by
    dsimp only [C]
    rw [ite_eq_right (not_lt.mpr hjn),ite_eq_right (lt_irrefl _)]
  rw [hLeft,hMid,hEnd,insertionWeight,ite_eq_right hn.ne',ite_eq_left rfl]
  by_cases hj' : j < n
  · dsimp only [Ht,f,t,q]
    rw [ite_eq_left hj',ite_eq_left hj']
    convert marked_grouped_cancellation w (a j) (a n) A B h b ht hq using 1; ring
  · have he : j=n := hjn.antisymm (not_lt.mp hj')
    dsimp only [Ht,f,t,q]
    rw [ite_eq_right hj',ite_eq_right hj',he,sub_self,zero_mul,add_zero]
    convert marked_grouped_terminal w (a n) A B H hq using 1; ring

#print axioms marked_one_order_sum
end KiwiLean.Speyer
