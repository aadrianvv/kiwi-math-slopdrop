import KiwiLean.R406.FactorDouble

/-! The repeated zero would make the derivative vanish at the corresponding rotated one-point. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

theorem double_flat {i j : ℕ} (ne : i ≠ j) (e : E i = E j) (d : Differentiable ℂ g) :
    HasDerivAt (fun t : ℝ => g t) 0 (E i) := by
  let x := E i
  have p := P.pos i
  have z : g x = 0 := (P.root_iff h _).mpr ⟨i,rfl⟩
  let K := fun t : ℝ => |t - x| * ‖g (-(t:ℂ))‖ / x^2
  have L : Tendsto K (𝓝[≠] x) (𝓝 0) := by
    have hc : Continuous K := by
      have := d.continuous
      unfold K
      fun_prop
    have eq : K x = 0 := by simp [K]
    rw [←eq]; exact (hc.tendsto x).mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope,tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ L
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p)] with t ht tp
  have nt : t ≠ x := ht
  have b := P.double_bound ne e (show 0 ≤ t from le_of_lt tp)
  rw [norm_div,norm_div,←mul_div_assoc] at b
  have bd := (div_le_div_iff_of_pos_right (norm_pos_iff.mpr h.nonzero)).mp b
  change ‖slope (fun t : ℝ => g t) x t‖ ≤ K t
  rw [slope_def_module, z, sub_zero, norm_smul, norm_inv,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ |t-x|⁻¹)).trans ?_
  have ax : 0 < |t-x| := abs_pos.mpr (sub_ne_zero.mpr nt)
  change |t - x|⁻¹ * ((|t - x| / x)^2 * _) ≤ |t - x| * _ / x^2
  field_simp
  exact le_rfl

theorem lower_flat {i j : ℕ} (ne : i ≠ j) (e : E i = E j) (d : Differentiable ℂ g) :
    HasDerivAt (fun t : ℝ => g (conj ω * t)) 0 (E i) := by
  let L : ℂ → ℂ := fun z => g (conj ω * (conj ω * z))
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  have a := ((P.double_flat h ne e d).mul ((dl (E i)).hasDerivAt.comp_ofReal)).const_sub 1
  have z : g (E i) = 0 := (P.root_iff h _).mpr ⟨i,rfl⟩
  have eq : (fun t : ℝ => 1 - g t * L t) = (fun t : ℝ => g (conj ω * t)) := by
    funext t
    have H := h (conj ω * t)
    rw [←mul_assoc,ω_mul_conj,one_mul] at H
    unfold L
    rw [H, sub_sub_cancel]
  rw [←eq]
  simpa [z] using! a

end PositiveProduct
end KiwiLean.R406
