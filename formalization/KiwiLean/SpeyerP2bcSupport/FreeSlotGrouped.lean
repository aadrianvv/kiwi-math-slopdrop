module

public import KiwiLean.SpeyerP2bcSupport.FreeSlotRatio

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer Polynomial
open scoped BigOperators Classical Polynomial

theorem insertion_region_telescope {n j : ℕ} (hn : 0<n) (hj : 0<j) (hjn : j≤n)
    (f : ℕ → ℝ) (A B D : ℝ[X]) :
    (∑ i ∈ Finset.range (n+1), C (insertionWeight n f i) *
      (if i<j then A else if i<n then B else D)) =
      C (-f j)*A+C (f j-f n)*B+C (f n)*D := by
  let G (i : ℕ) := if i<j then A else if i<n then B else D
  change (∑ i ∈ Finset.range (n+1), C (insertionWeight n f i) * G i) = _
  rw [Finset.sum_range_succ,←Finset.sum_range_add_sum_Ico (fun i => C (insertionWeight n f i) * G i) hjn]
  have H (i) (hi : i ∈ Finset.range j) : G i = A := ite_eq_left (Finset.mem_range.mp hi)
  have K (i) (hi : i ∈ Finset.Ico j n) : G i = B := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
    exact (ite_eq_right (not_lt.mpr hl)).trans (ite_eq_left hu)
  have T : G n = D := by dsimp only [G]; rw [ite_eq_right (not_lt.mpr hjn),ite_eq_right (lt_irrefl _)]
  rw [Finset.sum_congr rfl (fun i hi => congrArg (fun y => C (insertionWeight n f i)*y) (H i hi)),
    Finset.sum_congr rfl (fun i hi => congrArg (fun y => C (insertionWeight n f i)*y) (K i hi)),
    ←Finset.sum_mul,←Finset.sum_mul,←map_sum,←map_sum,
    insertion_before_pivot hn hj hjn,insertion_middle hn hj hjn,T,insertionWeight,
    ite_eq_right hn.ne',ite_eq_left rfl]

theorem insertion_polynomial_one_order {n j : ℕ} (hn : 0<n) (hj : 0<j) (hjn : j≤n)
    (w : ℝ) (a : ℕ → ℝ) (hWj : w≠a j) (hWn : w≠a n) (P : ℝ[X]) :
    (∑ i ∈ Finset.range (n+1),
      C (insertionWeight n (fun i => 1/(w-a i)) i) *
        (if i<j then C (a j)*(if j<n then insertQuotientRoot (a j) P else P) else
          if i<n then C w*insertQuotientRoot w P else
          C w*(if j<n then insertQuotientRoot (a n) P else P))) =
      if j<n then insertQuotientRoot (a j) P else P := by
  rw [insertion_region_telescope hn hj hjn]
  by_cases h : j<n
  · simp only [h,ite_true,one_div]
    have K := insertion_three_regions w (a j) (a n) hWj hWn P
    simp only [map_neg,map_sub]
    linear_combination -K
  · have H : j=n := hjn.antisymm (not_lt.mp h)
    subst j
    simp only [lt_self_iff_false,ite_false,sub_self,map_zero,zero_mul,add_zero,one_div,map_neg]
    have K := insertion_pivot_last w (a n) hWn P
    linear_combination -K

#print axioms insertion_polynomial_one_order
end KiwiLean.Speyer.Structure.Cells
