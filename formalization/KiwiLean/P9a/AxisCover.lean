import KiwiLean.P9a.AxisVolume
import KiwiLean.P9a.WidthTransport

/-! Applying polynomial covering transference in an anisotropic norm. -/
namespace KiwiLean.P9a.Geometry
open Module Wave2_6
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : E} {a s H : ℝ} {d : ℕ}

def AxisShort (L : Submodule ℤ E) (n : E) (a s H : ℝ) : Prop :=
  ∃ w : E, w ≠ 0 ∧ s * ‖stretch n a w‖ ≤ H ∧ ∀ x ∈ L, ∃ k : ℤ, ⟪w,x⟫ = k

theorem short_of_pullback (g : RVec d ≃ₗ[ℝ] E) (hn : ‖n‖ = 1)
    (ha : 0 < a) (hs : 0 < s)
    (h : ShortDual (transported (g.trans (axisEquiv hn ha.ne').symm)) (H/s)) :
    AxisShort (transported g) n a s H := by
  obtain ⟨y, hy, hb, hi⟩ := h
  refine ⟨stretch n a⁻¹ y, ?_, ?_, ?_⟩
  · intro he
    apply hy
    rw [← stretch_inv hn ha.ne' y, he, map_zero]
  · rw [stretch_inv hn ha.ne', mul_comm]
    exact (le_div_iff₀ hs).mp hb
  intro x hx
  obtain ⟨z, rfl⟩ := (mem_transported g x).mp hx
  rw [stretch_inner]
  exact hi _ ((mem_transported _ _).mpr ⟨z, rfl⟩)

theorem axis_cover [FiniteDimensional ℝ E] (g : RVec d ≃ₗ[ℝ] E)
    (hn : ‖n‖ = 1) (ha : 0 < a) (hs : 0 < s) (hH : 0 < H)
    (h : ¬AxisShort (transported g) n a s H) (x : E) :
    ∃ z ∈ transported g, x-z ∈ oval n a 0 ((finrank ℝ E : ℝ)^2 / (H / s)) := by
  let e := axisEquiv hn ha.ne'
  have hh : ¬ShortDual (transported (g.trans e.symm)) (H/s) :=
    mt (short_of_pullback g hn ha hs) h
  obtain ⟨z, hz, hb⟩ := cover_of_no_short_dual (transported (g.trans e.symm))
    (div_pos hH hs) hh (e.symm x)
  obtain ⟨w, hw⟩ := (mem_transported _ _).mp hz
  refine ⟨e z, (mem_transported _ _).mpr ⟨w, ?_⟩, mem_oval.mpr ⟨e.symm x - z, hb, ?_⟩⟩
  · rw [← hw, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change 0 + e (e.symm x - z) = x - e z
  rw [zero_add, map_sub, LinearEquiv.apply_symm_apply]

theorem standard_cover (g : RVec d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hd : 0 < d)
    (ha : 0 < a) (hs : 0 < s) (h : ¬AxisShort (transported g) v a s ((d:ℝ)^3))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ z ∈ transported g, x-z ∈ oval v a 0 (s / d) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simpa only [finrank_euclideanSpace_fin,
    show (d:ℝ)^2 / ((d:ℝ)^3 / s) = s/d by field_simp] using
    axis_cover g hv ha hs (by positivity) h x

#print axioms standard_cover
end
end KiwiLean.P9a.Geometry
