import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

open scoped InnerProductSpace

namespace KiwiLean.Wave1_1

/-- A nonzero orthogonal projection of a lattice vector cannot be too short
when projecting away a shortest lattice vector. The lift is shifted by an
actual integer multiple before applying shortestness. -/
theorem shortest_dual_projected_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : AddSubgroup E) {u v : E} (t : ℝ)
    (hu : u ∈ D) (hv : v ≠ 0) (horth : ⟪v, u⟫_ℝ = 0)
    (hlift : v + t • u ∈ D)
    (hshort : ∀ y ∈ D, y ≠ 0 → ‖u‖ ≤ ‖y‖) :
    (3 / 4 : ℝ) * ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let m : ℤ := round t
  have hm : |t - (m : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hmem : v + (t - (m : ℝ)) • u ∈ D := by
    have hz := D.zsmul_mem hu m
    rw [← Int.cast_smul_eq_zsmul ℝ] at hz
    convert D.sub_mem hlift hz using 1
    rw [sub_smul]
    abel
  have hdecomp :
      ‖v + (t - (m : ℝ)) • u‖ ^ 2 =
        ‖v‖ ^ 2 + (|t - (m : ℝ)| * ‖u‖) ^ 2 := by
    have hz : ⟪v, (t - (m : ℝ)) • u⟫_ℝ = 0 := by
      rw [real_inner_smul_right, horth, mul_zero]
    simpa only [pow_two, norm_smul, Real.norm_eq_abs] using
      norm_add_sq_eq_norm_sq_add_norm_sq_real hz
  have hnpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnonzero : v + (t - (m : ℝ)) • u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdecomp
    nlinarith [sq_nonneg (|t - (m : ℝ)| * ‖u‖)]
  have hs := hshort _ hmem hnonzero
  have hs2 : ‖u‖ ^ 2 ≤ ‖v + (t - (m : ℝ)) • u‖ ^ 2 := by
    gcongr
  have hmul : |t - (m : ℝ)| * ‖u‖ ≤ (1 / 2 : ℝ) * ‖u‖ :=
    mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  have hmul2 : (|t - (m : ℝ)| * ‖u‖) ^ 2 ≤ ((1 / 2 : ℝ) * ‖u‖) ^ 2 := by
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hmul _
  rw [hdecomp] at hs2
  nlinarith


/-- A covering radius on the height-zero sublattice lifts to the entire lattice
by rounding the height and using the orthogonal squared-distance identity. -/
theorem cover_from_primitive_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) {u a : E} (ha : a ∈ L) (hua : ⟪u, a⟫_ℝ = 1)
    (B : ℝ)
    (hslice : ∀ y : E, ⟪u, y⟫_ℝ = 0 →
      ∃ z, z ∈ L ∧ ⟪u, z⟫_ℝ = 0 ∧ ‖y - z‖ ^ 2 ≤ B)
    (x : E) :
    ∃ z ∈ L, ‖x - z‖ ^ 2 ≤ B + (1 / 4 : ℝ) / ‖u‖ ^ 2 := by
  have hu : u ≠ 0 := by
    intro h
    rw [h] at hua
    simp at hua
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hq : (‖u‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero _ hu'.ne'
  let q := ⟪u, x⟫_ℝ
  let m : ℤ := round q
  let s := (q - (m : ℝ)) / ‖u‖ ^ 2
  let y := x - s • u - m • a
  have hs : s * ‖u‖ ^ 2 = q - (m : ℝ) := div_mul_cancel₀ _ hq
  have hm : ⟪u, m • a⟫_ℝ = (m : ℝ) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hua, mul_one]
  have hsy : ⟪u, y⟫_ℝ = 0 := by
    dsimp [y]
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hs, hm]
    change q - (q - (m : ℝ)) - (m : ℝ) = 0
    ring
  obtain ⟨z, hz, huz, hdist⟩ := hslice y hsy
  refine ⟨z + m • a, L.add_mem hz (L.zsmul_mem ha m), ?_⟩
  have he : x - (z + m • a) = (y - z) + s • u := by dsimp [y]; abel
  have horth : ⟪y - z, s • u⟫_ℝ = 0 := by
    rw [real_inner_comm, real_inner_smul_left, inner_sub_right, hsy, huz, sub_self, mul_zero]
  have hnorm : ‖x - (z + m • a)‖ ^ 2 = ‖y - z‖ ^ 2 + ‖s • u‖ ^ 2 := by
    rw [he]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have habs : |q - (m : ℝ)| ≤ 1 / 2 := abs_sub_round q
  have hnorm_s : ‖s • u‖ = |q - (m : ℝ)| / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    dsimp [s]
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖u‖)]
    field_simp [hu'.ne']
  have hbound : ‖s • u‖ ≤ (1 / 2 : ℝ) / ‖u‖ := by
    rw [hnorm_s]
    exact div_le_div_of_nonneg_right habs hu'.le
  have hbound2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [div_pow] at hbound2
  norm_num at hbound2
  rw [hnorm]
  linarith


/-- An integer-valued functional on the height-zero slice lifts to the whole
lattice by subtracting its value at a height-one lattice vector. -/
theorem dual_lift_from_primitive_slice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) {u a v : E} (ha : a ∈ L) (hua : ⟪u, a⟫_ℝ = 1)
    (hu : ∀ x ∈ L, ∃ m : ℤ, ⟪u, x⟫_ℝ = m)
    (hv : ∀ x ∈ L, ⟪u, x⟫_ℝ = 0 → ∃ m : ℤ, ⟪v, x⟫_ℝ = m) :
    ∀ x ∈ L, ∃ m : ℤ, ⟪v - ⟪v, a⟫_ℝ • u, x⟫_ℝ = m := by
  intro x hx
  obtain ⟨n, hn⟩ := hu x hx
  have hslice : x - n • a ∈ L := L.sub_mem hx (L.zsmul_mem ha n)
  have horth : ⟪u, x - n • a⟫_ℝ = 0 := by
    rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hua, mul_one, hn, sub_self]
  obtain ⟨m, hm⟩ := hv _ hslice horth
  refine ⟨m, ?_⟩
  rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right] at hm
  rw [inner_sub_left, real_inner_smul_left, hn, mul_comm ⟪v, a⟫_ℝ, hm]

#print axioms shortest_dual_projected_sq
#print axioms cover_from_primitive_slice
#print axioms dual_lift_from_primitive_slice
end KiwiLean.Wave1_1

