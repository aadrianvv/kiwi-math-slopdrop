import KiwiLean.P9a.TransferenceBox

/-! Either the primal lattice or its integral dual has a short vector. -/
namespace KiwiLean.P9a.Geometry
open Set Module Submodule
open scoped Matrix
noncomputable section

variable {n : ℕ}

theorem integral_pairing {b c : Basis (Fin n) ℝ (Fin n → ℝ)}
    (hp : ∀ i j, b i ⬝ᵥ c j = if i = j then 1 else 0)
    {x y : Fin n → ℝ} (hx : x ∈ span ℤ (range b)) (hy : y ∈ span ℤ (range c)) :
    ∃ k : ℤ, x ⬝ᵥ y = k := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hi hj =>
    obtain ⟨i, rfl⟩ := hi
    obtain ⟨j, rfl⟩ := hj
    exact ⟨if i = j then 1 else 0, by simp [hp]⟩
  | zero_left => exact ⟨0, by simp⟩
  | zero_right => exact ⟨0, by simp⟩
  | add_left x y z _ _ _ h h' =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    exact ⟨i+j, by rw [add_dotProduct, hi, hj, Int.cast_add]⟩
  | add_right x y z _ _ _ h h' =>
    obtain ⟨i, hi⟩ := h
    obtain ⟨j, hj⟩ := h'
    exact ⟨i+j, by rw [dotProduct_add, hi, hj, Int.cast_add]⟩
  | smul_left r x y _ _ h =>
    obtain ⟨i, hi⟩ := h
    exact ⟨r*i, by rw [smul_dotProduct, hi, Int.cast_mul, zsmul_eq_mul]⟩
  | smul_right r x y _ _ h =>
    obtain ⟨i, hi⟩ := h
    exact ⟨r*i, by rw [dotProduct_smul, hi, Int.cast_mul, zsmul_eq_mul]⟩

theorem box_alternative [NeZero n] (b : Basis (Fin n) ℝ (Fin n → ℝ))
    {r : ℝ} (hr : 0 < r) :
    (∃ x ∈ span ℤ (range b), x ≠ 0 ∧ ∀ i, |x i| ≤ r) ∨
    (∃ y : Fin n → ℝ, y ≠ 0 ∧ (∀ i, |y i| ≤ r⁻¹) ∧
      ∀ x ∈ span ℤ (range b), ∃ k : ℤ, x ⬝ᵥ y = k) := by
  rcases le_or_gt |(Matrix.of b).det| (r^n) with h | h
  · exact Or.inl (short_box b hr h)
  obtain ⟨c, hd, hc⟩ := reciprocal_basis b
  have he : |(Matrix.of c).det| ≤ (r⁻¹)^n := by
    rw [hd, inv_pow]
    exact inv_anti₀ (by positivity) h.le
  obtain ⟨y, hy, hn, hh⟩ := short_box c (inv_pos.mpr hr) he
  exact Or.inr ⟨y, hn, hh, fun _ hx ↦ integral_pairing hc hx hy⟩

#print axioms box_alternative
end
end KiwiLean.P9a.Geometry
