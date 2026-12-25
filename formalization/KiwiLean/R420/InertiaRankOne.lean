import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring

/-! A rank-one correction that does not vanish on the original radical increases the rank
by exactly one. This supplies the rank hypothesis of Inertia.add_positive/negative once
the geometric circuit-wall factorization and a surviving radical vector are known. -/
noncomputable section
namespace KiwiLean.R420.Signature
open Module
set_option autoImplicit false
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {B C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {f : Dual ℝ E} {c : ℝ}

theorem rank_one_of_radical (sym : ∀ x y, B x y = B y x)
    (update : ∀ x y, C x y = B x y + c * f x * f y)
    (hc : c ≠ 0) {z : E} (hz : z ∈ B.ker) (hf : f z ≠ 0) :
    finrank ℝ C.range = finrank ℝ B.range + 1 := by
  have Bz : B z = 0 := LinearMap.mem_ker.mp hz
  have zero (x : E) : B x z = 0 := by rw [sym x z, Bz]; rfl
  have fne : f ≠ 0 := fun h => hf (by rw [h]; rfl)
  have f_not : f ∉ B.range := by
    rintro ⟨x, e⟩
    exact hf (by rw [← e, zero])
  have Cz : C z = (c * f z) • f := by
    ext y
    rw [update, Bz]
    simp
  have f_mem : f ∈ C.range := by
    refine ⟨(c * f z)⁻¹ • z, ?_⟩
    rw [map_smul, Cz, smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hf), one_smul]
  have B_le : B.range ≤ C.range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨x - (f x / f z) • z, ?_⟩
    ext y
    rw [update, map_sub, map_smul, Bz, smul_zero, sub_zero, map_sub, map_smul]
    simp only [smul_eq_mul]
    rw [div_mul_cancel₀ _ hf, sub_self, mul_zero, zero_mul, add_zero]
  have C_le : C.range ≤ B.range ⊔ ℝ ∙ f := by
    rintro _ ⟨x,rfl⟩
    have eq : C x = B x + (c * f x) • f := by
      ext y
      rw [update]
      rfl
    rw [eq]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f))
  have eq : C.range = B.range ⊔ ℝ ∙ f :=
    le_antisymm C_le (sup_le B_le ((Submodule.span_singleton_le_iff_mem _ _).mpr f_mem))
  rw [eq]
  have h := Submodule.finrank_sup_add_finrank_inf_eq B.range (ℝ ∙ f)
  rw [(Submodule.disjoint_span_singleton_of_notMem f_not).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton fne] at h
  exact h

#print axioms rank_one_of_radical
end KiwiLean.R420.Signature
