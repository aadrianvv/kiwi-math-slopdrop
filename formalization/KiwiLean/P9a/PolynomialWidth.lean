import KiwiLean.P9a.WidthLevels
import KiwiLean.P9a.UniformReduction

/-! Polynomial layer bound for every positive dimension. -/
namespace KiwiLean.P9a
open Filter Wave2_6 _root_.KiwiLean.P9a.Geometry
noncomputable section

/-- All lattice points lie on at most 17 d^4 L^(1/d) parallel integral
hyperplanes, where L is the total number of lattice points. -/
theorem polynomial_width {d : ℕ} (hd : 1 ≤ d) : WidthBound d (17 * (d : ℝ)^4) := by
  intro P
  rcases P.pts.eq_empty_or_nonempty with hem | hne
  · let i : Fin d := ⟨0, hd⟩
    let f : ZVec d →ₗ[ℤ] ℤ := LinearMap.proj i
    refine ⟨f, ?_, ?_⟩
    · intro he
      have hh : (1 : ℤ) = 0 := LinearMap.congr_fun he (fun _ ↦ 1)
      exact one_ne_zero hh
    rw [hem, Finset.image_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : (1 : ℝ) ≤ P.pts.card := by
    exact_mod_cast (show 1 ≤ P.pts.card from Finset.card_pos.mpr hne)
  let r := (P.pts.card : ℝ) ^ (1 / (d : ℝ))
  have hr : 1 ≤ r := Real.one_le_rpow hL (by positivity)
  have hr' : 0 ≤ r := zero_le_one.trans hr
  let u := ⌊r⌋₊ + 1
  have hu : 0 < u := Nat.succ_pos _
  have hlu : P.pts.card < u ^ d := by
    have hh := pow_lt_pow_left₀ (Nat.lt_floor_add_one r) hr' (show d ≠ 0 by omega)
    rw [show r ^ d = (P.pts.card : ℝ) from by
      unfold r
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]] at hh
    unfold u
    exact_mod_cast hh
  obtain ⟨f, hf, hb⟩ := levels hd hu P hlu hne
  refine ⟨f, hf, hb.trans ?_⟩
  have hu' : (u : ℝ) ≤ 2*r := by
    unfold u
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hr']
  have hi := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 8*(d : ℝ)^4 by positivity)
  have hj : 1 ≤ (d : ℝ)^4 * r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd') hr
  change 8 * (d : ℝ)^4 * u + 1 ≤ 17 * (d : ℝ)^4 * r
  linarith only [hi, hj]

theorem eventual_width : EventualWidth :=
  eventualWidth_of_polynomial (by norm_num : (0 : ℝ) ≤ 17) 4
    (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd using polynomial_width hd)

/-- Geometric total-count bound alone now suffices. -/
theorem uniform_of_total {A : ℕ → ℝ}
    (ht : ∀ d, 1 ≤ d → 0 ≤ A d ∧ TotalBound d (A d))
    (ha : ∀ᶠ d : ℕ in atTop, A d ≤ 2 ^ d) : UniformHelly :=
  uniform_of_total_and_width ht ha eventual_width

#print axioms polynomial_width
#print axioms uniform_of_total
end
end KiwiLean.P9a
