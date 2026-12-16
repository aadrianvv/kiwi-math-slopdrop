import KiwiLean.R404.WindowAtomLimits

/-! Any interior tent is eventually supported on complete mesh cells
inside its fixed compact window. The number of selected cells is at most
the window length times the mesh parameter. -/

open Filter MeasureTheory Set Finset
open scoped Topology

namespace KiwiLean.R404

theorem interior_tent_mesh_cover {a b : ℝ} (ha : 0 ≤ a)
    (z : WindowTent a b) (M : ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop) :
    ∀ᶠ i in atTop, let m := ⌈M i*a⌉₊; let n := ⌊M i*b⌋₊
      m ≤ n ∧ a ≤ (m : ℝ)/(M i) ∧ (n : ℝ)/(M i) ≤ b ∧
        Metric.closedBall z.1.1 z.1.2 ⊆ Icc ((m : ℝ)/(M i)) ((n : ℝ)/(M i)) ∧
        ((Finset.Ico m n).card : ℝ) ≤ (b-a)*M i := by
  let c := z.1.1
  let r := z.1.2
  have hr : 0 < r := z.2.1
  have cLeft : c-r ∈ Ioo a b := by
    apply z.2.2
    rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hr.le]
  have cRight : c+r ∈ Ioo a b := by
    apply z.2.2
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr.le]
  have hab : a < b := cLeft.1.trans cLeft.2
  let δ := min ((c-r)-a) (b-(c+r))
  have δpos : 0 < δ := lt_min (sub_pos.mpr cLeft.1) (sub_pos.mpr cRight.2)
  have inv : Tendsto (fun n => (M n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp diverges
  filter_upwards [inv.eventually_lt_const δpos] with i small
  dsimp only
  let m := ⌈M i*a⌉₊
  let n := ⌊M i*b⌋₊
  have nl : (n : ℝ) ≤ M i*b := Nat.floor_le (mul_nonneg (hM i).le (ha.trans hab.le))
  have ml : M i*a ≤ (m : ℝ) := Nat.le_ceil _
  have mg : (m : ℝ) < M i*a+1 := Nat.ceil_lt_add_one (mul_nonneg (hM i).le ha)
  have ng : M i*b < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have left : a ≤ (m : ℝ)/M i := by
    apply (le_div_iff₀ (hM i)).mpr
    simpa [mul_comm] using ml
  have right : (n : ℝ)/M i ≤ b := by
    apply (div_le_iff₀ (hM i)).mpr
    simpa [mul_comm] using nl
  have ml' : (m : ℝ)/M i < a+(M i)⁻¹ := by
    calc
      _ < (M i*a+1)/M i := div_lt_div_of_pos_right mg (hM i)
      _ = _ := by field_simp [(hM i).ne']
  have ng' : b-(M i)⁻¹ < (n : ℝ)/M i := by
    have := div_lt_div_of_pos_right ng (hM i)
    have h₁ : (M i*b)/M i = b := by field_simp [(hM i).ne']
    rw [h₁, add_div, one_div] at this
    linarith
  have mlc : (m : ℝ)/M i ≤ c-r :=
    ml'.le.trans (by linarith [small.trans_le (min_le_left ((c-r)-a) (b-(c+r)))])
  have nrc : c+r ≤ (n : ℝ)/M i :=
    (by linarith [small.trans_le (min_le_right ((c-r)-a) (b-(c+r))) ] :
      c+r ≤ b-(M i)⁻¹).trans ng'.le
  have hmn : m ≤ n := by
    have h : (m : ℝ) ≤ (n : ℝ) :=
      (div_le_div_iff_of_pos_right (hM i)).mp (mlc.trans ((by linarith : c-r ≤ c+r).trans nrc))
    exact_mod_cast h
  refine ⟨hmn,left,right,?_,?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    exact ⟨mlc.trans (by linarith [hx.1]), (by linarith [hx.2] : x ≤ c+r).trans nrc⟩
  · rw [Nat.card_Ico, Nat.cast_sub hmn]
    nlinarith [ml,nl]

#print axioms interior_tent_mesh_cover

end KiwiLean.R404
