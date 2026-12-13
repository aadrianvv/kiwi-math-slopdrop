import KiwiLean.R001.LatticeCoordinates
import KiwiLean.R001.PolytopeFacets

/-! Clear denominators without changing the halfspaces, then make each
lattice normal primitive by dividing out its positive image generator. -/
namespace KiwiLean.R001
open Finset
noncomputable section

theorem integral_row_denominators {J : Type*} [Fintype J] (a : J → ℚ) :
    ∃ (D : ℕ) (u : J → ℤ), 0 < D ∧ ∀ j, (u j:ℚ) = (D:ℚ)*a j := by
  let D := ∏ j, (a j).den
  refine ⟨D,fun j ↦ (a j).num * (D/(a j).den:ℕ),?_,?_⟩
  · exact prod_pos fun j _ ↦ (a j).den_pos
  · intro j
    have H := Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun j ↦ (a j).den) (mem_univ j))
    have Hj : ((a j).den:ℚ) * (↑(D/(a j).den):ℚ) = D := by exact_mod_cast H
    have he := (div_eq_iff (by exact_mod_cast (a j).den_pos.ne' : ((a j).den:ℚ) ≠ 0)).mp
      (a j).num_div_den
    rw [Int.cast_mul,Int.cast_natCast,he,← Hj]
    ring

/-- Every nonzero integer linear form is a positive integer multiple of
a surjective integer linear form. -/
theorem primitive_factor {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : M →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ (g : ℤ) (f' : M →ₗ[ℤ] ℤ), 0 < g ∧ Function.Surjective f' ∧
      ∀ z, g * f' z = f z := by
  let I : Ideal ℤ := f.range
  let v : ℤ := Submodule.IsPrincipal.generator I
  have hv : Ideal.span {v} = I := Ideal.span_singleton_generator I
  have hn : v ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.range_eq_bot.mp
    change I = ⊥
    rw [← hv,hz]
    simp
  let g : ℤ := v.natAbs
  have hg : 0 < g := Int.natCast_pos.mpr (Int.natAbs_pos.mpr hn)
  have hD (z : M) : g ∣ f z :=
    Int.natAbs_dvd.mpr (Ideal.mem_span_singleton.mp (hv ▸ (show f z ∈ I from ⟨z,rfl⟩)))
  have hG : g ∈ I := hv ▸ Ideal.mem_span_singleton.mpr (Int.dvd_natAbs.mpr (dvd_refl v))
  let f' : M →ₗ[ℤ] ℤ := {
    toFun := fun z ↦ f z / g
    map_add' := by
      intro x y
      apply mul_left_cancel₀ hg.ne'
      rw [Int.mul_ediv_cancel' (hD (x+y)),mul_add,
        Int.mul_ediv_cancel' (hD x),Int.mul_ediv_cancel' (hD y),map_add]
    map_smul' := by
      intro c x
      simp only [map_smul,RingHom.id_apply,smul_eq_mul]
      apply mul_left_cancel₀ hg.ne'
      rw [Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (hD x) c),mul_left_comm g c,
        Int.mul_ediv_cancel' (hD x)] }
  have hF (z : M) : g * f' z = f z := Int.mul_ediv_cancel' (hD z)
  refine ⟨g,f',hg,?_,hF⟩
  obtain ⟨z,hz⟩ : ∃ z, f z = g := hG
  have h1 : f' z = 1 := by
    apply mul_left_cancel₀ hg.ne'
    rw [hF,hz,mul_one]
  intro y
  exact ⟨y • z,by simp [h1]⟩

/-- Replace a nonzero rational row by a primitive integral row and rescale
the support height by the same positive factor. -/
theorem primitive_rational_row {J : Type*} [Fintype J] (a : J → ℚ)
    (ha : halfspaceRow a ≠ 0) :
    ∃ (s : ℚ) (f : (J → ℤ) →ₗ[ℤ] ℤ), 0 < s ∧ Function.Surjective f ∧
      ∀ x, realHeight f x = (s:ℝ) * halfspaceRow a x := by
  classical
  obtain ⟨D,u,hD,hu⟩ := integral_row_denominators a
  let f₀ : (J → ℤ) →ₗ[ℤ] ℤ := ∑ j : J, u j • LinearMap.proj j
  have hb (j : J) : f₀ (Pi.single j 1) = u j := by
    simp [f₀,LinearMap.sum_apply,Pi.single_apply,mul_ite]
  have h₀ : f₀ ≠ 0 := by
    intro hz
    apply ha
    have ha' (j : J) : a j = 0 := by
      have hh := hb j
      rw [hz,LinearMap.zero_apply] at hh
      have h := hu j
      rw [← hh,Int.cast_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hD.ne')
    ext x
    simp [halfspaceRow_apply,ha']
  obtain ⟨g,f,hg,hf,he⟩ := primitive_factor f₀ h₀
  refine ⟨(D:ℚ)/(g:ℚ),f,div_pos (by exact_mod_cast hD) (by exact_mod_cast hg),hf,?_⟩
  intro x
  have hgj : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hj (j : J) : (f (Pi.single j 1):ℝ) = ((D:ℝ)/(g:ℝ))*(a j:ℝ) := by
    apply mul_left_cancel₀ hgj
    have h₁ : (g:ℝ) * (f (Pi.single j 1):ℝ) = (u j:ℝ) := by
      exact_mod_cast (he (Pi.single j 1)).trans (hb j)
    have h₂ : (u j:ℝ) = (D:ℝ)*(a j:ℝ) := by exact_mod_cast hu j
    rw [h₁,h₂,← mul_assoc,mul_comm (g:ℝ),div_mul_cancel₀ _ hgj]
  simp only [realHeight,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,hj,halfspaceRow_apply,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast,
    mul_sum,mul_assoc]

#print axioms primitive_rational_row
end
end KiwiLean.R001
