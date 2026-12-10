import Mathlib.Analysis.InnerProductSpace.Subspace
import KiwiLean.Nill.Wave1_1SliceSpan
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

open scoped InnerProductSpace
namespace KiwiLean.Wave1_1

def integerDual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) : AddSubgroup E where
  carrier := {u | ∀ x ∈ L, ∃ m : ℤ, ⟪u, x⟫_ℝ = m}
  zero_mem' := fun _ _ => ⟨0, by simp⟩
  add_mem' := by
    intro u v hu hv x hx
    obtain ⟨m, hm⟩ := hu x hx
    obtain ⟨n, hn⟩ := hv x hx
    exact ⟨m+n, by rw [inner_add_left, hm, hn, Int.cast_add]⟩
  neg_mem' := by
    intro u hu x hx
    obtain ⟨m, hm⟩ := hu x hx
    exact ⟨-m, by rw [inner_neg_left, hm, Int.cast_neg]⟩

noncomputable def realHeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : E →ₗ[ℝ] ℝ :=
  (innerSL ℝ u).toLinearMap

noncomputable def zeroSlice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) (u : E) : AddSubgroup (LinearMap.ker (realHeight u)) :=
  L.comap (LinearMap.ker (realHeight u)).subtype.toAddMonoidHom

theorem dual_slice_spans
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : AddSubgroup E) {u : E} (hu : u ≠ 0)
    (hspan : Submodule.span ℝ (integerDual L : Set E) = ⊤) :
    Submodule.span ℝ (integerDual (zeroSlice L u) :
      Set (LinearMap.ker (realHeight u))) = ⊤ := by
  let f := realHeight u
  have hn : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  let b : E := (‖u‖ ^ 2)⁻¹ • u
  have hb : f b = 1 := by
    change ⟪u, (‖u‖ ^ 2)⁻¹ • u⟫_ℝ = 1
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ hn]
  let r : E →ₗ[ℝ] E := LinearMap.id - f.smulRight b
  have hr (x : E) : r x = x - f x • b := rfl
  have hk (x : E) : r x ∈ f.ker := by
    rw [LinearMap.mem_ker, hr, map_sub, map_smul, smul_eq_mul, hb, mul_one, sub_self]
  let p := r.codRestrict f.ker hk
  have hp (x : E) : (p x : E) = r x := rfl
  have hsurj : Function.Surjective p := by
    intro y
    refine ⟨y, Subtype.ext ?_⟩
    have hy : f y = 0 := y.property
    rw [hp, hr, hy, zero_smul, sub_zero]
  refine span_top_of_linear_image p hsurj hspan ?_
  rintro _ ⟨z, hz, rfl⟩ y hy
  have hyL : (y : E) ∈ L := hy
  have hy0 : ⟪u, (y : E)⟫_ℝ = 0 := y.property
  obtain ⟨m, hm⟩ := hz _ hyL
  refine ⟨m, ?_⟩
  change ⟪(p z : E), (y : E)⟫_ℝ = m
  rw [hp, hr, inner_sub_left, hm, real_inner_smul_left]
  have hby : ⟪b, (y : E)⟫_ℝ = 0 := by
    dsimp [b]
    rw [real_inner_smul_left, hy0, mul_zero]
  rw [hby, mul_zero, sub_zero]

#print axioms dual_slice_spans
end KiwiLean.Wave1_1

