import KiwiLean.S0006.VariableGauge
import KiwiLean.S0006.Sections
/-! Fixed-dimensional companion: exact sufficient convexity criterion for
shallow waist sections, using the transverse norm and the generalized gauge. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sublevel condition on the transverse gauge. -/
lemma transverse_gauge_unit_iff (s : ℝ) (hs : 0 ≤ s) (e x : E) :
    ‖transverse e x‖-s*(axial e x)^2/‖transverse e x‖ ≤ 1 ↔
      ‖transverse e x‖^2-‖transverse e x‖-s*(axial e x)^2 ≤ 0 := by
  by_cases hn : ‖transverse e x‖=0
  · rw [hn]; simp [mul_nonneg hs (sq_nonneg _)]
  · have hp : 0 < ‖transverse e x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    constructor
    · intro h
      have h' : ‖transverse e x‖-1 ≤ s*(axial e x)^2/‖transverse e x‖ := by linarith
      have := (le_div_iff₀ hp).mp h'
      nlinarith
    · intro h
      have h' : (‖transverse e x‖-1)*‖transverse e x‖ ≤ s*(axial e x)^2 := by nlinarith
      have := (le_div_iff₀ hp).mpr h'
      linarith

/-- On a subspace satisfying 2s ℓ²≤||transverse||², the transverse-linear
map is injective. Its range inherits a real inner product; transport the
axial functional there and use the exact generalized gauge lemma. -/
theorem convex_shallow_section_raw (s : ℝ) (hs : 0 < s) (e : E) (he : ‖e‖=1) (S : Submodule ℝ E)
    (hS : ∀ x ∈ S, s*(axial e x)^2 ≤ (1/2:ℝ)*‖transverse e x‖^2) :
    Convex ℝ ({x : E | |axial e x| ≤ 1 ∧ ‖transverse e x‖^2-‖transverse e x‖-s*(axial e x)^2 ≤ 0} ∩ (S : Set E)) := by
  let tr := (transverse e).comp S.subtype
  have hinj : Function.Injective tr := by
    intro u v huv
    have h₀ : transverse e ((u:E)-(v:E)) = 0 := by
      change transverse e (u:E) = transverse e (v:E) at huv
      rw [map_sub,huv,sub_self]
    have hb := hS ((u:E)-(v:E)) (S.sub_mem u.property v.property)
    rw [h₀,norm_zero] at hb
    have ha : axial e ((u:E)-(v:E)) = 0 := by
      by_contra! hne
      nlinarith [mul_pos hs (sq_pos_of_ne_zero hne)]
    have hn := norm_decompose e he ((u:E)-(v:E))
    rw [ha,h₀,norm_zero] at hn
    have hnorm : ‖(u:E)-(v:E)‖=0 := by nlinarith [norm_nonneg ((u:E)-(v:E))]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
  let iso := LinearEquiv.ofInjective tr hinj
  let ell : LinearMap.range tr →ₗ[ℝ] ℝ := ((axial e).comp S.subtype).comp iso.symm.toLinearMap
  have hbound : ∀ w : LinearMap.range tr, s*(ell w)^2 ≤ (1/2:ℝ)*‖w‖^2 := by
    intro w
    have hh := hS (iso.symm w : E) (iso.symm w).property
    have heq : transverse e (iso.symm w : E) = (w:E) := by
      have h := iso.apply_symm_apply w
      exact congrArg Subtype.val h
    rw [heq] at hh
    exact hh
  have hC := convex_param_section s hs.le ell hbound
  have hC' := hC.linear_preimage iso.toLinearMap
  have hC'' : Convex ℝ {x : S | ‖transverse e (x:E)‖-s*(axial e (x:E))^2/‖transverse e (x:E)‖ ≤ 1} := by
    convert hC' using 1
    ext x
    have heq : (ell (iso x)) = axial e (x:E) := by simp [ell]
    simp [paramGauge,heq,iso,tr]
  have hC''' : Convex ℝ {x : S | ‖transverse e (x:E)‖^2-‖transverse e (x:E)‖-s*(axial e (x:E))^2 ≤ 0} := by
    convert hC'' using 1
    ext x
    exact (transverse_gauge_unit_iff s hs.le e x).symm
  have hAx : Convex ℝ {x : S | |axial e (x:E)| ≤ 1} := by
    have hset : {x : S | |axial e (x:E)| ≤ 1} = ((axial e).comp S.subtype) ⁻¹' Icc (-1:ℝ) 1 := by
      ext x
      change |axial e (x:E)| ≤ 1 ↔ -(1:ℝ) ≤ axial e (x:E) ∧ axial e (x:E) ≤ 1
      exact abs_le
    rw [hset]
    exact (convex_Icc (𝕜 := ℝ) (-1:ℝ) 1).linear_preimage _
  have hfull := hAx.inter hC'''
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  have hx' : (⟨x,hx₂⟩ : S) ∈ {x : S | |axial e (x:E)| ≤ 1} ∩
    {x : S | ‖transverse e (x:E)‖^2-‖transverse e (x:E)‖-s*(axial e (x:E))^2 ≤ 0} := hx₁
  have hy' : (⟨y,hy₂⟩ : S) ∈ {x : S | |axial e (x:E)| ≤ 1} ∩
    {x : S | ‖transverse e (x:E)‖^2-‖transverse e (x:E)‖-s*(axial e (x:E))^2 ≤ 0} := hy₁
  have hh := hfull hx' hy' ha hb hab
  exact ⟨hh,S.add_mem (S.smul_mem a hx₂) (S.smul_mem b hy₂)⟩

end KiwiLean.S0006
