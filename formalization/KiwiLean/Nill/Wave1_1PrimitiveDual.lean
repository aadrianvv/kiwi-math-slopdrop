import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

open scoped InnerProductSpace

namespace KiwiLean.Wave1_1

/-- A shortest nonzero element of the dual lattice has a height-one
primal lattice vector; it cannot be an integral multiple of a smaller dual. -/
theorem shortest_dual_has_height_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) {u : E} (hu : u ≠ 0)
    (hint : ∀ x ∈ L, ∃ m : ℤ, ⟪u, x⟫_ℝ = m)
    (hnear : ∃ x ∈ L, ⟪u, x⟫_ℝ ≠ 0)
    (hshort : ∀ v : E, v ≠ 0 →
      (∀ x ∈ L, ∃ n : ℤ, ⟪v, x⟫_ℝ = n) → ‖u‖ ≤ ‖v‖) :
    ∃ a ∈ L, ⟪u, a⟫_ℝ = 1 := by
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ x ∈ L, ⟪u, x⟫_ℝ = m}
      zero_mem' := ⟨0, L.zero_mem, by simp⟩
      add_mem' := by
        rintro m n ⟨x, hx, hmx⟩ ⟨y, hy, hny⟩
        refine ⟨x+y, L.add_mem hx hy, ?_⟩
        rw [inner_add_right, hmx, hny, Int.cast_add]
      neg_mem' := by
        rintro m ⟨x, hx, hmx⟩
        exact ⟨-x, L.neg_mem hx, by rw [inner_neg_right, hmx, Int.cast_neg]⟩ }
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp H.isAddCyclic
  have hdiv (m : ℤ) (hm : m ∈ H) : (g : ℤ) ∣ m := by
    have hm' : (⟨m, hm⟩ : H) ∈ AddSubgroup.zmultiples g := by rw [hg]; trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm'
    exact ⟨k, by simpa [zsmul_eq_mul, mul_comm] using congrArg Subtype.val hk.symm⟩
  have hg0 : (g : ℤ) ≠ 0 := by
    intro he
    obtain ⟨x, hx, hxne⟩ := hnear
    obtain ⟨m, hm⟩ := hint x hx
    have hmd := hdiv m ⟨x, hx, hm⟩
    rw [he, zero_dvd_iff] at hmd
    exact hxne (by simpa [hmd] using hm)
  let b : ℝ := (g : ℤ)
  have hb : b ≠ 0 := by dsimp [b]; exact_mod_cast hg0
  have hvint : ∀ x ∈ L, ∃ n : ℤ, ⟪b⁻¹ • u, x⟫_ℝ = n := by
    intro x hx
    obtain ⟨m, hm⟩ := hint x hx
    obtain ⟨k, hk⟩ := hdiv m ⟨x, hx, hm⟩
    refine ⟨k, ?_⟩
    rw [real_inner_smul_left, hm, hk, Int.cast_mul]
    change b⁻¹ * (b * (k : ℝ)) = (k : ℝ)
    field_simp
  have hvone := hshort (b⁻¹ • u) (smul_ne_zero (inv_ne_zero hb) hu) hvint
  rw [norm_smul, Real.norm_eq_abs, abs_inv] at hvone
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hb1 : |b| ≤ 1 := by
    have h : (1 : ℝ) * ‖u‖ ≤ |b|⁻¹ * ‖u‖ := by simpa using hvone
    exact (one_le_inv₀ (abs_pos.mpr hb)).mp ((mul_le_mul_iff_left₀ hu0).mp h)
  have hg1 : (g : ℤ) = 1 ∨ (g : ℤ) = -1 := by
    have hle : (g : ℤ) ≤ 1 := by
      have h : ((g : ℤ) : ℝ) ≤ 1 := (le_abs_self b).trans hb1
      exact_mod_cast h
    have hge : -1 ≤ (g : ℤ) := by
      have h : (-1 : ℝ) ≤ ((g : ℤ) : ℝ) := neg_le.mp ((neg_le_abs b).trans hb1)
      exact_mod_cast h
    omega
  obtain ⟨x, hx, he⟩ := g.property
  rcases hg1 with h | h
  · exact ⟨x, hx, by simpa [h] using he⟩
  · refine ⟨-x, L.neg_mem hx, ?_⟩
    rw [inner_neg_right, he, h]
    norm_num

#print axioms shortest_dual_has_height_one
end KiwiLean.Wave1_1

