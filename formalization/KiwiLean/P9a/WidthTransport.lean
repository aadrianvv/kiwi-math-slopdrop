import KiwiLean.P9a.WidthNormalize
import KiwiLean.P9a.Transference

/-! Transporting the standard lattice and its dual in normalized coordinates. -/
namespace KiwiLean.P9a.Geometry
open Module Submodule Wave2_6
open scoped RealInnerProductSpace
noncomputable section

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev transported (g : RVec d ≃ₗ[ℝ] E) : Submodule ℤ E :=
  span ℤ (Set.range ((Pi.basisFun ℝ (Fin d)).map g))

theorem mem_transported (g : RVec d ≃ₗ[ℝ] E) (x : E) :
    x ∈ transported g ↔ ∃ z : ZVec d, g (standardLattice z) = x := by
  let b := (Pi.basisFun ℝ (Fin d)).map g
  have he (v : E) (i) : b.repr v i = g.symm v i := by
    change b.equivFun v i = g.symm v i
    rw [show b = (Pi.basisFun ℝ (Fin d)).map g from rfl, Basis.map_equivFun,
      Pi.basisFun_equivFun]
    rfl
  rw [b.mem_span_iff_repr_mem ℤ]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, (g.eq_symm_apply.mp ?_)⟩
    funext i
    exact (hz i).trans (he x i)
  rintro ⟨z, rfl⟩ i
  exact ⟨z i, by rw [he, g.symm_apply_apply]; rfl⟩

theorem integral_form (g : RVec d ≃ₗ[ℝ] E) {y : E} (hy : y ≠ 0)
    (h : ∀ x ∈ transported g, ∃ k : ℤ, ⟪y, x⟫ = k) :
    ∃ f : ZVec d →ₗ[ℤ] ℤ, f ≠ 0 ∧ ∀ z, ⟪y, g (standardLattice z)⟫ = f z := by
  choose q hq using fun z : ZVec d ↦ h (g (standardLattice z)) ((mem_transported _ _).mpr ⟨z, rfl⟩)
  let F : ZVec d →+ ℤ :=
    { toFun := q
      map_zero' := by
        apply Int.cast_injective (α := ℝ)
        rw [← hq, show standardLattice (0 : ZVec d) = 0 by ext; simp [standardLattice],
          map_zero, inner_zero_right, Int.cast_zero]
      map_add' := by
        intro a b
        apply Int.cast_injective (α := ℝ)
        rw [Int.cast_add, ← hq, ← hq, ← hq, std_add, map_add, inner_add_right] }
  refine ⟨F.toIntLinearMap, ?_, hq⟩
  intro hf
  have hh : span ℝ (transported g : Set E) ≤ LinearMap.ker (innerₗ E y) := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨z, rfl⟩ := (mem_transported g x).mp hx
    have hz : q z = 0 := LinearMap.congr_fun hf z
    rw [SetLike.mem_coe, LinearMap.mem_ker, innerₗ_apply_apply, hq, hz, Int.cast_zero]
  have hs : IsZLattice ℝ (transported g) := inferInstance
  rw [hs.span_top] at hh
  exact hy (inner_self_eq_zero.mp (show ⟪y, y⟫ = 0 from hh (Submodule.mem_top (R := ℝ) (x := y))))

#print axioms integral_form
end
end KiwiLean.P9a.Geometry
