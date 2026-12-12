import KiwiLean.R011Ratios

namespace KiwiLean.R011.Cap

/-- Temporary envelope before the strict-majority count in dimension three. -/
def bound (d : ℕ) : ℚ := if d ≤ 3 then 3/4 else H d

private theorem density_le_bound {j : ℕ} (hj : 2 ≤ j) :
    exposureDensity j ≤ bound j := by
  by_cases h : j < 8
  · interval_cases j <;> norm_num [bound, H, exposureDensity, exposureFactor, Nat.choose]
  · have le : exposureDensity j ≤ exposureDensity 8 := by
      rw [exposureDensity_eq, exposureDensity_eq]
      exact mul_le_mul_of_nonneg_left (c_antitone (by omega : (8 + 2) / 2 ≤ (j + 2) / 2))
        (by norm_num)
    exact le.trans (by unfold bound H; split_ifs <;> first | omega | norm_num [exposureDensity, exposureFactor, Nat.choose])

private theorem bound_lo (j : ℕ) : 1/2 ≤ bound j := by
  unfold bound H
  split_ifs <;> norm_num

private theorem bound_hi (j : ℕ) : bound j ≤ 3/4 := by
  unfold bound H
  split_ifs <;> norm_num

private theorem bound_hi' {j : ℕ} (hj : 4 ≤ j) : bound j ≤ 5/8 := by
  unfold bound H
  split_ifs <;> first | norm_num1; done | omega

private theorem bound_mul (j k : ℕ) : bound j * bound k ≤ bound (j+k) := by
  have pos (d : ℕ) : 0 ≤ bound d := le_trans (by norm_num) (bound_lo d)
  by_cases hj : 4 ≤ j
  · exact (mul_le_mul (bound_hi' hj) (bound_hi k) (pos k) (by norm_num)).trans
      (le_trans (by norm_num) (bound_lo _))
  by_cases hk : 4 ≤ k
  · exact (mul_le_mul (bound_hi j) (bound_hi' hk) (pos k) (by norm_num)).trans
      (le_trans (by norm_num) (bound_lo _))
  apply (mul_le_mul (bound_hi j) (bound_hi k) (pos k) (by norm_num)).trans
  unfold bound H
  split_ifs <;> first | norm_num1; done | omega

theorem unary_le_bound (d : ℕ) : bound d / 2 + 1/4 ≤ bound (d+1) := by
  by_cases h : d ≤ 8
  · interval_cases d <;> norm_num [bound, H]
  · have h₁ : 8 < d := by omega
    have h₂ : 8 < d+1 := by omega
    simp [bound, H, show ¬d ≤ 3 by omega, show ¬d+1 ≤ 3 by omega,
      show ¬d ≤ 2 by omega, show ¬d+1 ≤ 2 by omega, show ¬d ≤ 5 by omega,
      show ¬d+1 ≤ 5 by omega, show ¬d ≤ 7 by omega, show ¬d+1 ≤ 7 by omega,
      h₁.ne', h₂.ne']
    norm_num

private theorem product_le_bound {l : List ℕ} (hl : l ≠ []) (hs : ∀ j ∈ l, 2 ≤ j) :
    (l.map exposureDensity).prod ≤ bound l.sum := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    have hj := density_le_bound (hs j (by simp))
    by_cases h : l = []
    · simpa [h] using hj
    have hk := ih h fun i hi => hs i (List.mem_cons_of_mem j hi)
    rw [List.map_cons, List.prod_cons, List.sum_cons]
    have pos : 0 ≤ exposureDensity j := by unfold exposureDensity; positivity
    exact (mul_le_mul_of_nonneg_left hk pos).trans
      ((mul_le_mul_of_nonneg_right hj (le_trans (by norm_num) (bound_lo _))).trans (bound_mul _ _))

theorem trace_bound {α : Type} [DecidableEq α] {F : Finset (Finset α)} {l : List ℕ}
    (tr : ExposureTrace F l) (nonzero : 0 < l.sum) :
    (F.card : ℚ) / 2 ^ l.sum ≤ bound l.sum := by
  apply tr.density_le_product.trans
  apply product_le_bound (by rintro rfl; simp at nonzero)
  clear nonzero
  induction tr with
  | start => simp
  | next _ _ _ _ _ _ _ hV _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hV
    exact ih j hj

end KiwiLean.R011.Cap
