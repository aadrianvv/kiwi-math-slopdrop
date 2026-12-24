import KiwiLean.S0006.Gauge
import KiwiLean.S0006.Gram
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Span.Defs

/-! S0006: the full deterministic construction and good-sample convexity,
with the actual axial functional and central/affine spans. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def axial (e : E) : E →ₗ[ℝ] ℝ where
  toFun x := ⟪e,x⟫_ℝ
  map_add' x y := inner_add_right e x y
  map_smul' t x := by simp [real_inner_smul_right]

@[simp] theorem axial_apply (e x : E) : axial e x = ⟪e,x⟫_ℝ := rfl

noncomputable def transverse (e : E) : E →ₗ[ℝ] E where
  toFun x := x - (axial e x) • e
  map_add' x y := by simp only [map_add, add_smul]; abel
  map_smul' t x := by simp [smul_sub, smul_smul]

@[simp] theorem transverse_apply (e x : E) : transverse e x = x - (axial e x) • e := rfl

lemma norm_decompose (e : E) (he : ‖e‖ = 1) (x : E) :
    ‖x‖^2 = (axial e x)^2 + ‖transverse e x‖^2 := by
  rw [transverse_apply, norm_sub_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs,
    real_inner_smul_right, axial_apply]
  rw [real_inner_comm x e]
  ring

noncomputable def hourglass (e : E) : Set E := {x | gauge (axial e) x ≤ 1}

lemma gauge_unit_iff (ell : E →ₗ[ℝ] ℝ) (x : E) :
    gauge ell x ≤ 1 ↔ ‖x‖^2-‖x‖-(3/5:ℝ)*(ell x)^2 ≤ 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  unfold gauge
  constructor
  · intro h
    have h' : (‖x‖-1) ≤ (3/5:ℝ)*(ell x)^2/‖x‖ := by linarith
    have := (le_div_iff₀ hp).mp h'
    nlinarith
  · intro h
    have h' : (‖x‖-1)*‖x‖ ≤ (3/5:ℝ)*(ell x)^2 := by nlinarith
    have := (le_div_iff₀ hp).mpr h'
    linarith

theorem hourglass_closed (e : E) : IsClosed (hourglass e) := by
  have h : hourglass e = {x : E | ‖x‖^2-‖x‖-(3/5:ℝ)*⟪e,x⟫_ℝ^2 ≤ 0} := by
    ext x; exact gauge_unit_iff (axial e) x
  rw [h]
  apply isClosed_le _ continuous_const
  exact ((continuous_norm.pow 2).sub continuous_norm).sub
    (continuous_const.mul ((continuous_const.inner continuous_id).pow 2))

theorem hourglass_ball_subset (e : E) : Metric.closedBall (0:E) 1 ⊆ hourglass e := by
  intro x hx
  have hn : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  change gauge (axial e) x ≤ 1
  unfold gauge
  have : 0 ≤ (3/5:ℝ)*(axial e x)^2/‖x‖ := by positivity
  linarith

theorem hourglass_subset_outer (e : E) (he : ‖e‖ = 1) :
    hourglass e ⊆ Metric.closedBall (0:E) (5/2) := by
  intro x hx
  by_cases h0 : x = 0
  · norm_num [h0]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
  have hh : ‖x‖^2-‖x‖-(3/5:ℝ)*(axial e x)^2 ≤ 0 :=
    (gauge_unit_iff (axial e) x).mp hx
  have hb : (axial e x)^2 ≤ ‖x‖^2 := by
    nlinarith [norm_decompose e he x, sq_nonneg ‖transverse e x‖]
  have : (‖x‖ - 5/2)*‖x‖ ≤ 0 := by nlinarith
  have : ‖x‖ - 5/2 ≤ 0 := nonpos_of_mul_nonpos_left this hn
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith

theorem hourglass_compact [ProperSpace E] (e : E) (he : ‖e‖ = 1) : IsCompact (hourglass e) :=
  Metric.isCompact_of_isClosed_isBounded (hourglass_closed e)
    (Metric.isBounded_closedBall.subset (hourglass_subset_outer e he))

theorem hourglass_symmetric (e x : E) : x ∈ hourglass e ↔ -x ∈ hourglass e := by
  simp [hourglass, gauge, norm_neg]

theorem hourglass_star (e : E) : StarConvex ℝ (0:E) (hourglass e) := by
  intro x hx a b ha hb hab
  change gauge (axial e) x ≤ 1 at hx
  change gauge (axial e) (a • (0:E)+b • x) ≤ 1
  rw [smul_zero, zero_add, gauge_smul (axial e) x b hb]
  nlinarith [mul_le_mul_of_nonneg_left hx hb]

/-- The nonnormalized samples need only be in the latitude range:
this establishes their ratio of axial coordinate to transverse norm. -/
theorem transverse_nonzero (e : E) (he : ‖e‖ = 1) {x : E} (hx : x ≠ 0)
    (hlat : (axial e x)^2 ≤ (4/9:ℝ)*‖x‖^2) : transverse e x ≠ 0 := by
  intro hz
  have hn := norm_pos_iff.mpr hx
  have h := norm_decompose e he x
  rw [hz, norm_zero] at h
  nlinarith [sq_pos_of_pos hn]

lemma slope_bound (e : E) (he : ‖e‖ = 1) {x : E} (hx : x ≠ 0)
    (hlat : (axial e x)^2 ≤ (4/9:ℝ)*‖x‖^2) :
    (axial e x / ‖transverse e x‖)^2 ≤ 4/5 := by
  have hp := norm_pos_iff.mpr (transverse_nonzero e he hx hlat)
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  nlinarith [norm_decompose e he x]

noncomputable def transUnit (e x : E) : E :=
  (‖transverse e x‖⁻¹ : ℝ) • transverse e x

lemma transUnit_norm (e : E) {x : E} (hn : transverse e x ≠ 0) :
    ‖transUnit e x‖ = 1 := by
  have hp := norm_pos_iff.mpr hn
  unfold transUnit
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

lemma rescale_transUnit (e : E) {x : E} (hn : transverse e x ≠ 0) (a : ℝ) :
    (a*‖transverse e x‖) • transUnit e x = a • transverse e x := by
  have hp := norm_pos_iff.mpr hn
  rw [transUnit, smul_smul, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

lemma rescale_slope (e : E) {x : E} (hn : transverse e x ≠ 0) (a : ℝ) :
    (a*‖transverse e x‖)*(axial e x / ‖transverse e x‖) = a*axial e x := by
  have hp := norm_pos_iff.mpr hn
  field_simp [hp.ne']

/-- Every good two-dimensional sampled span has axial norm at most 16/25. -/
theorem good_two_span (e : E) (he : ‖e‖ = 1) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlx : (axial e x)^2 ≤ (4/9:ℝ)*‖x‖^2) (hly : (axial e y)^2 ≤ (4/9:ℝ)*‖y‖^2)
    (hxy : |⟪transUnit e x,transUnit e y⟫_ℝ| ≤ 1/10) :
    ∀ z ∈ Submodule.span ℝ ({x,y} : Set E), (axial e z)^2 ≤ (16/25:ℝ)*‖z‖^2 := by
  intro z hz
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  have hnx := transverse_nonzero e he hx hlx
  have hny := transverse_nonzero e he hy hly
  have hp := good_two_projection (transUnit e x) (transUnit e y)
    (transUnit_norm e hnx) (transUnit_norm e hny) hxy
    (a*‖transverse e x‖) (b*‖transverse e y‖)
    (axial e x / ‖transverse e x‖) (axial e y / ‖transverse e y‖)
    (slope_bound e he hx hlx) (slope_bound e he hy hly)
  rw [rescale_slope e hnx, rescale_slope e hny,
    rescale_transUnit e hnx, rescale_transUnit e hny] at hp
  rw [norm_decompose e he]
  simpa only [map_add, map_smul, smul_eq_mul] using hp

/-- Every good three-sample span has axial norm at most 3/4. -/
theorem good_three_span (e : E) (he : ‖e‖ = 1) {x y z : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hlx : (axial e x)^2 ≤ (4/9:ℝ)*‖x‖^2) (hly : (axial e y)^2 ≤ (4/9:ℝ)*‖y‖^2)
    (hlz : (axial e z)^2 ≤ (4/9:ℝ)*‖z‖^2)
    (hxy : |⟪transUnit e x,transUnit e y⟫_ℝ| ≤ 1/10)
    (hxz : |⟪transUnit e x,transUnit e z⟫_ℝ| ≤ 1/10)
    (hyz : |⟪transUnit e y,transUnit e z⟫_ℝ| ≤ 1/10) :
    ∀ v ∈ Submodule.span ℝ ({x,y,z} : Set E), (axial e v)^2 ≤ (3/4:ℝ)*‖v‖^2 := by
  intro v hv
  obtain ⟨a,b,c,rfl⟩ := Submodule.mem_span_triple.mp hv
  have hnx := transverse_nonzero e he hx hlx
  have hny := transverse_nonzero e he hy hly
  have hnz := transverse_nonzero e he hz hlz
  have hp := good_three_projection (transUnit e x) (transUnit e y) (transUnit e z)
    (transUnit_norm e hnx) (transUnit_norm e hny) (transUnit_norm e hnz) hxy hxz hyz
    (a*‖transverse e x‖) (b*‖transverse e y‖) (c*‖transverse e z‖)
    (axial e x / ‖transverse e x‖) (axial e y / ‖transverse e y‖) (axial e z / ‖transverse e z‖)
    (slope_bound e he hx hlx) (slope_bound e he hy hly) (slope_bound e he hz hlz)
  rw [rescale_slope e hnx, rescale_slope e hny, rescale_slope e hnz,
    rescale_transUnit e hnx, rescale_transUnit e hny, rescale_transUnit e hnz] at hp
  rw [norm_decompose e he]
  simpa only [map_add, map_smul, smul_eq_mul] using hp

/-- The subset of the ambient hourglass in a linear subspace endowed with the
projection bound is convex as a subset of the ambient space. -/
theorem convex_hourglass_inter (e : E) (S : Submodule ℝ E)
    (hS : ∀ x ∈ S, (axial e x)^2 ≤ (5/6:ℝ)*‖x‖^2) :
    Convex ℝ (hourglass e ∩ (S : Set E)) := by
  have hb : ∀ x : S, ((axial e).comp S.subtype x)^2 ≤ (5/6:ℝ)*‖x‖^2 := by
    intro x; exact hS x x.property
  have hC := convex_unit_section ((axial e).comp S.subtype) hb
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  have hx' : (⟨x,hx₂⟩ : S) ∈ {x : S | gauge ((axial e).comp S.subtype) x ≤ 1} := hx₁
  have hy' : (⟨y,hy₂⟩ : S) ∈ {x : S | gauge ((axial e).comp S.subtype) x ≤ 1} := hy₁
  have hh := hC hx' hy' ha hb hab
  exact ⟨hh, S.add_mem (S.smul_mem a hx₂) (S.smul_mem b hy₂)⟩

theorem good_two_section (e : E) (he : ‖e‖ = 1) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlx : (axial e x)^2 ≤ (4/9:ℝ)*‖x‖^2) (hly : (axial e y)^2 ≤ (4/9:ℝ)*‖y‖^2)
    (hxy : |⟪transUnit e x,transUnit e y⟫_ℝ| ≤ 1/10) :
    Convex ℝ (hourglass e ∩ (Submodule.span ℝ ({x,y} : Set E) : Set E)) := by
  apply convex_hourglass_inter e
  intro v hv
  nlinarith [good_two_span e he hx hy hlx hly hxy v hv, sq_nonneg ‖v‖]

theorem good_three_affine_section (e : E) (he : ‖e‖ = 1) {x y z : E}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hlx : (axial e x)^2 ≤ (4/9:ℝ)*‖x‖^2) (hly : (axial e y)^2 ≤ (4/9:ℝ)*‖y‖^2)
    (hlz : (axial e z)^2 ≤ (4/9:ℝ)*‖z‖^2)
    (hxy : |⟪transUnit e x,transUnit e y⟫_ℝ| ≤ 1/10)
    (hxz : |⟪transUnit e x,transUnit e z⟫_ℝ| ≤ 1/10)
    (hyz : |⟪transUnit e y,transUnit e z⟫_ℝ| ≤ 1/10) :
    Convex ℝ (hourglass e ∩ (affineSpan ℝ ({x,y,z} : Set E) : Set E)) := by
  have hC : Convex ℝ (hourglass e ∩ (Submodule.span ℝ ({x,y,z} : Set E) : Set E)) := by
    apply convex_hourglass_inter e
    intro v hv
    nlinarith [good_three_span e he hx hy hz hlx hly hlz hxy hxz hyz v hv, sq_nonneg ‖v‖]
  have hC' := hC.inter (affineSpan ℝ ({x,y,z} : Set E)).convex
  have heq : (hourglass e ∩ (Submodule.span ℝ ({x,y,z} : Set E) : Set E)) ∩
      (affineSpan ℝ ({x,y,z} : Set E) : Set E) =
      hourglass e ∩ (affineSpan ℝ ({x,y,z} : Set E) : Set E) := by
    ext v
    constructor
    · rintro ⟨⟨h₁,_⟩,h₂⟩; exact ⟨h₁,h₂⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨⟨h₁,affineSpan_subset_span h₂⟩,h₂⟩
  rwa [heq] at hC'

end KiwiLean.S0006
