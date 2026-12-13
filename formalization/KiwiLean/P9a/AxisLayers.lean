import KiwiLean.P9a.AxisTransition
import KiwiLean.P9a.TraceSites
import KiwiLean.P9a.WidthLevels

/-! A short dual normal gives few integral levels on a local patch. -/
namespace KiwiLean.P9a.Geometry
open Set Wave2_6 Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n w v u p : E} {s a D H : ℝ} {d : ℕ}

theorem convex_oval (n : E) (a : ℝ) (p : E) (s : ℝ) : Convex ℝ (oval n a p s) :=
  ((convex_closedBall _ _).linear_image (stretch n a)).translate p

private theorem oval_pair (hD : 1 ≤ D) (hs : 0 < s) (hw : s * ‖stretch n a w‖ ≤ 4*H)
    (hu : u ∈ oval n a p ((1+1/D)*s)) (hv : v ∈ oval n a p ((1+1/D)*s)) :
    |⟪w,u-v⟫| ≤ 16 * H := by
  obtain ⟨x, hx, rfl⟩ := mem_oval.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_oval.mp hv
  rw [add_sub_add_left_eq_sub, ← map_sub, ← stretch_inner]
  have hb : (1+1/D)*s ≤ 2*s := by
    refine mul_le_mul_of_nonneg_right ?_ hs.le
    have hh : 1/D ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hD)
    linarith
  have hh : ‖x-y‖ ≤ 4*s :=
    (norm_sub_le _ _).trans (by linarith only [hx, hy, hb])
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (by linarith only [hw]))

theorem oval_layers (g : RVec d ≃ₗ[ℝ] E) (o : ZVec d) (Q : Poly d)
    (hQ : Q.pts.Nonempty) (hD : 1 ≤ D) (hs : 0 < s) (hH : 0 < H)
    (hh : AxisShort (transported g) n a s (4*H))
    (h : ∀ z ∈ Q.pts, site g o z ∈ oval n a p ((1+1/D)*s)) :
    ∃ f : ZVec d →ₗ[ℤ] ℤ, f ≠ 0 ∧ ((Q.pts.image f).card : ℝ) ≤ 32*H + 1 := by
  obtain ⟨u, hu⟩ := hQ
  obtain ⟨w, hw, hb, hi⟩ := hh
  obtain ⟨f, hf, he⟩ := integral_form g hw hi
  refine ⟨f, hf, ?_⟩
  rw [show 32*H = 2*(16*H) by ring]
  apply integer_layers Q.pts f (f u) (by positivity)
  intro z hz
  have he' : g (standardLattice (z-u)) = site g o z - site g o u := by
    rw [site, site, ← map_sub, ← std_sub, sub_sub_sub_cancel_right]
  rw [← Int.cast_sub, ← map_sub, ← he, he']
  exact oval_pair hD hs hb (h z hz) (h u hu)

#print axioms oval_layers
end
end KiwiLean.P9a.Geometry
