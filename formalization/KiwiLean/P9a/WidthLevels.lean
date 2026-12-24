import KiwiLean.P9a.WidthPacking

/-! Turning a short integral normal into a count of occupied layers. -/
namespace KiwiLean.P9a.Geometry
open Set Wave2_6
open scoped RealInnerProductSpace
noncomputable section

theorem integer_layers {X : Type} (s : Finset X) (f : X → ℤ)
    (c : ℤ) {R : ℝ} (hR : 0 ≤ R) (h : ∀ x ∈ s, |(f x : ℝ) - c| ≤ R) :
    ((s.image f).card : ℝ) ≤ 2*R + 1 := by
  let n := ⌊R⌋
  have hn : 0 ≤ n := Int.le_floor.mpr (by simpa using hR)
  have hs : s.image f ⊆ Finset.Icc (c - n) (c + n) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hu : f x - c ≤ n := Int.le_floor.mpr
      (by rw [Int.cast_sub]; exact (abs_le.mp (h x hx)).2)
    have hl : c - f x ≤ n := Int.le_floor.mpr
      (by rw [Int.cast_sub]; linarith [(abs_le.mp (h x hx)).1])
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have he : ((Finset.Icc (c-n) (c+n)).card : ℤ) = c+n+1-(c-n) :=
    Int.card_Icc_of_le (c-n) (c+n) (by omega)
  have hh : ((Finset.Icc (c-n) (c+n)).card : ℝ) = (c:ℝ)+n+1-((c:ℝ)-n) := by
    exact_mod_cast he
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [hh]
  linarith [show (n : ℝ) ≤ R from Int.floor_le R]

variable {d u : ℕ}

private theorem norm_cube (hd : 0 < d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, |x i| ≤ 1) : ‖x‖ ≤ d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [← sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = (d : ℝ) := by simp
    _ ≤ _ := by nlinarith

theorem levels (hd : 0 < d) (hu : 0 < u) (P : Poly d) (hL : P.pts.card < u ^ d)
    (hne : P.pts.Nonempty) :
    ∃ f : ZVec d →ₗ[ℤ] ℤ, f ≠ 0 ∧
      ((P.pts.image f).card : ℝ) ≤ 8 * (d : ℝ)^4 * u + 1 := by
  obtain ⟨o, ho⟩ := hne
  obtain ⟨e, he, hc⟩ := normalize_trace hd P ho
  let g : RVec d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    e.trans (WithLp.linearEquiv 2 ℝ _).symm
  obtain ⟨y, hy, hb, hj⟩ := packed_dual hd hu P hL o g hc
  obtain ⟨f, hf, heq⟩ := integral_form g hy hj
  refine ⟨f, hf, ?_⟩
  rw [show 8 * (d : ℝ)^4 * u = 2 * (4 * (d : ℝ)^3 * u * d) by ring]
  apply integer_layers P.pts f (f o) (by positivity)
  intro x hx
  rw [← Int.cast_sub, ← map_sub, ← heq]
  have hi : ‖g (standardLattice (x-o))‖ ≤ d := norm_cube hd (he x hx)
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hb hi (norm_nonneg _) (by positivity))

#print axioms levels
end
end KiwiLean.P9a.Geometry
