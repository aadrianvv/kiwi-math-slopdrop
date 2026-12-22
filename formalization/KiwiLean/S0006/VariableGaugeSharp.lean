import KiwiLean.S0006.VariableGauge
import Mathlib.Analysis.Real.Sqrt
import KiwiLean.S0006.Sections
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Sharp deterministic necessity behind the sampled-span crossover:
on the equatorial plane containing an axial unit direction with weighted
squared axial functional >1/2, the positive unit-gauge set is nonconvex.
An explicit chord avoids differentiability/Hessian assumptions. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the putative sharp threshold, a pair of equator-symmetric points
has gauge strictly less than one while its midpoint has gauge one.
Scaling the two points to their gauge level then exhibits nonconvexity. -/
theorem paramGauge_nonconvex_of_orthogonal_pair
    (α : ℝ) (ell : E →ₗ[ℝ] ℝ) (u v : E)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : ⟪v,u⟫_ℝ=0) (hel : ell v=0)
    (ha : (1/2:ℝ) < α*(ell u)^2) (ha' : α*(ell u)^2 < 1) :
    ¬ Convex ℝ {x : E | paramGauge α ell x ≤ 1} := by
  let a := α*(ell u)^2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha2 : 1/2 < a := ha
  have ha1 : a < 1 := ha'
  let r := 2*a
  have hr : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hrad : 0 ≤ r^2-1 := by nlinarith
  let t := Real.sqrt (r^2-1)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht : t^2=r^2-1 := Real.sq_sqrt hrad
  let x := v+t • u
  let y := v-t • u
  have hx : ‖x‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr0.le).mp
    dsimp [x]
    rw [norm_add_sq_real]
    simp [hv,hu,huv,norm_smul,real_inner_smul_right,Real.norm_eq_abs,abs_of_nonneg ht0]
    linarith
  have hy : ‖y‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr0.le).mp
    dsimp [y]
    rw [norm_sub_sq_real]
    simp [hv,hu,huv,norm_smul,real_inner_smul_right,Real.norm_eq_abs,abs_of_nonneg ht0]
    linarith
  let q := r-a*t^2/r
  have hq0 : 0 < q := by
    dsimp [q]
    apply sub_pos.mpr
    apply (div_lt_iff₀ hr0).mpr
    nlinarith [mul_pos (sub_pos.mpr ha1) (sq_pos_of_pos hr0)]
  have hq1 : q < 1 := by
    dsimp [q]
    have hlt : (r-1)*r < a*t^2 := by
      have hh := mul_pos ha0 (sq_pos_of_pos (show 0 < 2*a-1 by linarith))
      rw [ht]
      dsimp [r]
      nlinarith
    have hh := (lt_div_iff₀ hr0).mpr hlt
    linarith
  have hgx : paramGauge α ell x = q := by
    rw [paramGauge,hx]
    simp [x,hel, q,a]
    ring
  have hgy : paramGauge α ell y = q := by
    rw [paramGauge,hy]
    simp [y,hel, q,a]
    ring
  intro hc
  let X := q⁻¹ • x
  let Y := q⁻¹ • y
  have hX : X ∈ {x : E | paramGauge α ell x ≤ 1} := by
    change paramGauge α ell (q⁻¹ • x) ≤ 1
    rw [paramGauge_smul α ell x _ (inv_nonneg.mpr hq0.le),hgx,inv_mul_cancel₀ hq0.ne']
  have hY : Y ∈ {x : E | paramGauge α ell x ≤ 1} := by
    change paramGauge α ell (q⁻¹ • y) ≤ 1
    rw [paramGauge_smul α ell y _ (inv_nonneg.mpr hq0.le),hgy,inv_mul_cancel₀ hq0.ne']
  have hmid := hc hX hY (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  have hsum : (1/2:ℝ) • X+(1/2:ℝ) • Y = q⁻¹ • v := by
    dsimp [X,Y,x,y]
    module
  rw [hsum] at hmid
  change paramGauge α ell (q⁻¹ • v) ≤ 1 at hmid
  rw [paramGauge_smul α ell v _ (inv_nonneg.mpr hq0.le)] at hmid
  have hg : paramGauge α ell v = 1 := by simp [paramGauge,hv,hel]
  rw [hg,mul_one] at hmid
  have h := (inv_le_one₀ hq0).mp hmid
  linarith

/-- A real functional in dimension ≥2 has a perpendicular test direction. -/
private lemma unit_kernel_vector (ell : E →ₗ[ℝ] ℝ) (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ ell v = 0 := by
  have hex : ∃ v : E, ell v = 0 ∧ v ≠ 0 := by
    by_contra! h
    have hi : Function.Injective ell := by
      intro a b hab
      apply sub_eq_zero.mp
      apply h
      rw [map_sub,hab,sub_self]
    have hr := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_self] at hr
    omega
  obtain ⟨x,hx,hx0⟩ := hex
  refine ⟨(‖x‖⁻¹:ℝ) • x,?_,by simp [hx]⟩
  simp [norm_smul,norm_ne_zero_iff.mpr hx0]

/-- Sharpness is equivalent to the weighted projection threshold on the
*entire* space, not just for a named equatorial pair. -/
theorem convex_param_iff (α : ℝ) (hα : 0 ≤ α) (ell : E →ₗ[ℝ] ℝ)
    (hd : 2 ≤ Module.finrank ℝ E)
    (hstrict : ∀ u : E, ‖u‖=1 → α*(ell u)^2 < 1) :
    Convex ℝ {x : E | paramGauge α ell x ≤ 1} ↔
      ∀ x : E, α*(ell x)^2 ≤ (1/2:ℝ)*‖x‖^2 := by
  refine ⟨?_,convex_param_section α hα ell⟩
  intro hc x
  by_contra! hbad
  obtain ⟨v,hv,hellv⟩ := unit_kernel_vector ell hd
  let w := x - (⟪v,x⟫_ℝ : ℝ) • v
  have hew : ell w = ell x := by simp [w,hellv]
  have hwv : ⟪v,w⟫_ℝ = 0 := by simp [w,inner_sub_right,real_inner_smul_right,hv]
  have hn : ‖w‖^2 ≤ ‖x‖^2 := by
    have hh := norm_decompose v hv x
    change ‖x‖^2 = (axial v x)^2 + ‖w‖^2 at hh
    linarith [sq_nonneg (axial v x)]
  have hn0 : w ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hew
    rw [← hew] at hbad
    nlinarith [sq_nonneg ‖x‖]
  let u := (‖w‖⁻¹:ℝ) • w
  have hwpos := norm_pos_iff.mpr hn0
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hwpos.ne']
  have huv : ⟪v,u⟫_ℝ=0 := by simp [u,real_inner_smul_right,hwv]
  have hev : (ell u)^2*‖w‖^2 = (ell x)^2 := by
    dsimp [u]
    rw [map_smul,smul_eq_mul,hew]
    field_simp [hwpos.ne']
  have ha : (1/2:ℝ) < α*(ell u)^2 := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_right h (sq_nonneg ‖w‖)
    rw [mul_assoc,hev] at H
    linarith
  exact paramGauge_nonconvex_of_orthogonal_pair α ell u v hu hv huv hellv ha (hstrict _ hu) hc

/-- On every at-least-two-dimensional actual subspace the convexity of
the parametric hourglass section has a sharp if-and-only-if criterion. -/
theorem convex_param_subspace_iff (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1)
    (e : E) (he : ‖e‖ = 1) (S : Submodule ℝ E) (hd : 2 ≤ Module.finrank ℝ S) :
    Convex ℝ ({x : E | paramGauge α (axial e) x ≤ 1} ∩ (S : Set E)) ↔
      ∀ x ∈ S, α*(axial e x)^2 ≤ (1/2:ℝ)*‖x‖^2 := by
  let L := (axial e).comp S.subtype
  have hstrict : ∀ x : S, ‖x‖ = 1 → α*(L x)^2 < 1 := by
    intro x hx
    have hn : ‖(x:E)‖ = 1 := hx
    have hb : |L x| ≤ 1 := by simpa only [L,LinearMap.comp_apply,Submodule.subtype_apply,axial_apply,he,hn,mul_one] using abs_real_inner_le_norm e (x:E)
    have hsq : (L x)^2 ≤ 1 := by nlinarith [sq_abs (L x),mul_self_le_mul_self (abs_nonneg _) hb]
    have hmul := mul_le_mul_of_nonneg_left hsq hα
    linarith
  have hi := convex_param_iff α hα L hd hstrict
  constructor
  · intro hc x hx
    apply hi.mp _ (⟨x,hx⟩ : S)
    intro a ha b hb k l hk hl hkl
    have h := hc (show (a:E) ∈ {x : E | paramGauge α (axial e) x ≤ 1} ∩ (S : Set E) from ⟨ha,a.property⟩)
      (show (b:E) ∈ {x : E | paramGauge α (axial e) x ≤ 1} ∩ (S : Set E) from ⟨hb,b.property⟩) hk hl hkl
    exact h.1
  · intro hb x hx y hy k l hk hl hkl
    have hc := hi.mpr (fun x => hb (x:E) x.property)
    have hz := hc (show (⟨x,hx.2⟩:S) ∈ {a : S | paramGauge α L a ≤ 1} from hx.1)
      (show (⟨y,hy.2⟩:S) ∈ {a : S | paramGauge α L a ≤ 1} from hy.1) hk hl hkl
    exact ⟨hz,S.add_mem (S.smul_mem k hx.2) (S.smul_mem l hy.2)⟩

end KiwiLean.S0006
#print axioms KiwiLean.S0006.convex_param_subspace_iff
