module

public import KiwiLean.P16a.Window

/-! Uniform padding over the range of target exponents used in the intermediate case. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset
open scoped Nat.Prime

/-- A fixed auxiliary excess exponent suffices for all target sizes.
The auxiliary witness squared fits below the smallest target, and the
largest target still leaves enough terms for the auxiliary thinning. -/
theorem uniform_padding_cross :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (b : ℝ), π n ≤ k → 0.14 ≤ b → b ≤ 3/5 →
      (∀ A ⊆ Icc 1 n, A.card = k →
        ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π ⌊(n:ℝ)^((1:ℝ)/20)⌋₊ < X.card ∧
          X.card ≤ ⌊(n:ℝ)^b⌋₊) → f k n ≤ ⌊(n:ℝ)^b⌋₊ := by
  have hD : D (99/100) ≤ 1/100 := by
    refine D_le_iff_budget.mpr fun r hr ↦ ?_
    have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hr', show 0 ≤ 1/(r:ℝ) by positivity]
  have ha := Growth.floor (show 0 < (99:ℝ)/100 by norm_num)
  have hy := Growth.floor (show 0 < (1:ℝ)/20 by norm_num)
  have hmin := Growth.floor (show 0 < (0.14:ℝ) by norm_num)
  have hmax := Growth.floor (show 0 < (3:ℝ)/5 by norm_num)
  obtain ⟨δ,hδ,_,hstep⟩ := pair_thinning.small ha (by norm_num) (by norm_num)
    (hD.trans_lt (by norm_num : (1:ℝ)/100 < 1/20)) (by norm_num)
  have hbudget := eventually_padding_budget hy hmax ha (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hy.pos, hy.lt Growth.natSqrt (by norm_num),
    (hy.pow 2).lt hmin (by norm_num), hbudget, hstep, (Growth.floor hδ).pos]
    with n hn hpos hs hsq hbgt H hd k b hk hlo hhi hsmall
  have hmono : Monotone (fun c : ℝ ↦ ⌊(n:ℝ)^c⌋₊) := fun _ _ h ↦
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) h)
  refine f_le (forces_dichotomy (d := ⌊(n:ℝ)^((99:ℝ)/100)⌋₊) hpos hs.le
    (hsq.le.trans (hmono hlo))
    (le_trans ?_ (hbgt.trans hk)) hsmall ?_)
  · exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hmono hhi)) _) _
  · intro B hB hc
    obtain ⟨X,hX,hgain,hsize⟩ := H B hB hc
    exact ⟨X,hX,hsize,by omega⟩

theorem uniform_padding :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (b : ℝ), π n ≤ k → 1/6 ≤ b → b ≤ 3/5 →
      (∀ A ⊆ Icc 1 n, A.card = k →
        ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π ⌊(n:ℝ)^((1:ℝ)/20)⌋₊ < X.card ∧
          X.card ≤ ⌊(n:ℝ)^b⌋₊) → f k n ≤ ⌊(n:ℝ)^b⌋₊ := by
  filter_upwards [uniform_padding_cross] with n h k b hk hlo hhi
  exact h k b hk (by linarith) hhi

end KiwiLean.P16a
