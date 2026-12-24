import OrthantScaledBox

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- An entire independent phase box inside the prescribed rational tube.
Coordinates of zero weight stay zero; the fixed axis is exactly the scale. -/
theorem exists_scaled_phase_box {σ : Type*} [Fintype σ]
    (q : σ → ℚ) (r : σ) (hqr : q r = 1) (hq : ∀ i, 0 ≤ q i)
    (ε : ℚ) (hε : 0 < ε) (T M : ℕ) :
    ∃ B : ℕ, ∀ n ≥ B, ∃ start : σ → ℕ,
      (∀ j, 0 < q j → j ≠ r → T ≤ start j) ∧
      ∀ y : {i : σ // i ≠ r} → Fin M,
        let x : σ → ℕ := fun j => if hj : j = r then n
          else if q j = 0 then 0 else start j + (y ⟨j,hj⟩).val
        ∀ j, (n : ℚ)*(q j-ε) ≤ x j ∧ (x j : ℚ) ≤ n*(q j+ε) := by
  classical
  let δ (j : σ) := min ε (q j / 2)
  have he (j : σ) (hj : 0 < q j) : 0 < δ j := lt_min hε (by linarith)
  have hl (j : σ) (hj : 0 < q j) : 0 < q j - δ j := by
    have H := min_le_right ε (q j/2)
    change δ j ≤ q j/2 at H
    linarith
  have H (j : σ) (hj : 0 < q j) :=
    scaled_rat_interval_nat_block (q j-δ j) (q j+δ j) (hl j hj) (by linarith [he j hj]) T M
  let cut (j : σ) := if hj : 0 < q j then Classical.choose (H j hj) else 0
  let B := Finset.univ.sup cut
  refine ⟨B,fun n hn => ?_⟩
  have hcut (j : σ) (hj : 0 < q j) : n ≥ Classical.choose (H j hj) := by
    have hh : cut j ≤ B := Finset.le_sup (Finset.mem_univ _)
    change (if hj : 0 < q j then Classical.choose (H j hj) else 0) ≤ B at hh
    rw [dite_eq_left hj] at hh
    exact hh.trans hn
  let start (j : σ) := if hj : 0 < q j then
    Classical.choose (Classical.choose_spec (H j hj) n (hcut j hj)) else 0
  have hs (j : σ) (hj : 0 < q j) := Classical.choose_spec (Classical.choose_spec (H j hj) n (hcut j hj))
  have hs' (j : σ) (hj : 0 < q j) : start j =
      Classical.choose (Classical.choose_spec (H j hj) n (hcut j hj)) := dite_eq_left hj
  refine ⟨start,fun j hj _ => (hs' j hj).symm ▸ (hs j hj).1,fun y j => ?_⟩
  by_cases hj : j = r
  · subst j
    simp only [dite_true,hqr]
    constructor <;> nlinarith only [mul_nonneg (show (0:ℚ) ≤ n by positivity) hε.le]
  · simp only [dite_eq_right hj]
    by_cases hz : q j = 0
    · simp only [hz,ite_true,Nat.cast_zero,zero_sub,zero_add]
      exact ⟨mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hε.le),by positivity⟩
    · simp only [ite_eq_right hz]
      have hp : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm hz)
      rw [hs' j hp]
      obtain ⟨hlo,hhi⟩ := (hs j hp).2 (y ⟨j,hj⟩).val (y ⟨j,hj⟩).isLt
      have hδ : δ j ≤ ε := min_le_left _ _
      refine ⟨(mul_le_mul_of_nonneg_left (by linarith : q j-ε ≤ q j-δ j) (by positivity)).trans hlo.le,
        hhi.le.trans (mul_le_mul_of_nonneg_left (by linarith : q j+δ j ≤ q j+ε) (by positivity))⟩

#print axioms exists_scaled_phase_box
end KiwiLean.P3a
