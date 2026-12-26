import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! A common moving unit frame preserves every positive-aperture containment
and uniformly converges on bounded physical probes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Drive.ArcRead
open Set Filter Metric
open scoped Topology
private theorem rot_dist (u : ℂ) (unit : ‖u‖=1) (x y : ℂ) :
    dist (u*x) (u*y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,←mul_sub,norm_mul,unit,one_mul]

theorem rotated_in (u : ℂ) (unit : ‖u‖=1) (r : ℝ) (K D : Set ℂ) :
    thickening r ((fun z => u*z) '' K) ⊆ (fun z => u*z) '' D ↔ thickening r K ⊆ D := by
  have ne : u≠0 := norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)
  constructor
  · intro h z hz
    obtain ⟨k,hk,d⟩ := mem_thickening_iff.mp hz
    have mem : u*z ∈ thickening r ((fun y => u*y) '' K) :=
      mem_thickening_iff.mpr ⟨u*k,⟨k,hk,rfl⟩,(rot_dist u unit _ _).trans_lt d⟩
    obtain ⟨y,hy,eq⟩ := h mem
    exact (mul_left_cancel₀ ne eq) ▸ hy
  intro h y hy
  obtain ⟨_,⟨k,hk,rfl⟩,d⟩ := mem_thickening_iff.mp hy
  have eq : u*(u⁻¹*y)=y := mul_inv_cancel_left₀ ne _
  refine ⟨u⁻¹*y,h (mem_thickening_iff.mpr ⟨k,hk,?_⟩),eq⟩
  rwa [←rot_dist u unit,eq]

theorem rotate_uniform {K : Set ℂ} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (bounded : ∀ z ∈ K, ‖f z‖ ≤ 1) (uniform : TendstoUniformlyOn F f atTop K)
    {u : ℕ → ℂ} (unit : ∀ n, ‖u n‖=1) {v : ℂ} (phase : Tendsto u atTop (𝓝 v)) :
    TendstoUniformlyOn (fun n z => u n*F n z) (fun z => v*f z) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  have q := half_pos ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform _ q,
    Metric.tendsto_nhds.mp phase _ q] with n near angle z hz
  have cmp : dist (u n * f z) (v * f z) = dist (u n) v * ‖f z‖ := by
    rw [dist_eq_norm,dist_eq_norm,←sub_mul,norm_mul]
  have small := (mul_le_mul_of_nonneg_left (bounded z hz) (dist_nonneg : 0 ≤ dist (u n) v))
  rw [mul_one] at small
  have E := dist_triangle (u n*F n z) (u n*f z) (v*f z)
  rw [rot_dist _ (unit n),cmp] at E
  have near' := near z hz
  rw [dist_comm (v*f z)]
  rw [dist_comm (f z)] at near'
  linarith only [E,near',angle,small]

#print axioms rotated_in
#print axioms rotate_uniform
end KiwiLean.R404.Triangular.Drive.ArcRead
end
