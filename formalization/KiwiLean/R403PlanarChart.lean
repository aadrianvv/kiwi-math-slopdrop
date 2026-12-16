import KiwiLean.R403EdgeErosion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.FieldSimp

/-! # Coordinates adapted to a planar Minkowski summand

If Ω = Σ + [0,v] has nonempty interior in a real plane, choose the
height coordinate to have unit increment on v and scale a transverse
form so that the projection of Σ is a closed interval of length one.
-/

set_option autoImplicit false

open Set Filter Module
open scoped Classical Topology Pointwise

noncomputable section
namespace KiwiLean.R403.Riesz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E} {A Ω : Set E}

omit [FiniteDimensional ℝ E] in
private theorem interior_lower {l : E →L[ℝ] ℝ} {w : E} (hw : 0 < l w)
    {x : E} (hx : x ∈ interior Ω) : ∃ y ∈ Ω, l y < l x := by
  have ht : Tendsto (fun s : ℝ => x - s • w) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x - s • w) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨s, hs, hp⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioi 0)).exists
  refine ⟨x - s • w, hs, ?_⟩
  rw [map_sub, map_smul, smul_eq_mul]
  exact sub_lt_self _ (mul_pos hp hw)

private theorem plane_chart (hd : finrank ℝ E = 2)
    {f l : E →L[ℝ] ℝ} {w : E} (hv : v ≠ 0) (hf : f v = 0) (hw : 0 < f w)
    (hl : l v = 1) :
    ∃ e : E ≃L[ℝ] (Bool → ℝ), (∀ x, e x false = f x) ∧ (∀ x, e x true = l x) := by
  let T : E →ₗ[ℝ] (Bool → ℝ) :=
    LinearMap.pi fun i : Bool => if i then l.toLinearMap else f.toLinearMap
  have h₀ (x : E) : T x false = f x := rfl
  have h₁ (x : E) : T x true = l x := rfl
  have hn : f ≠ 0 := by intro h; rw [h, zero_apply] at hw; exact lt_irrefl _ hw
  have hi : Function.Injective T := by
    intro x y he
    have hz : T (x-y) = 0 := by rw [map_sub, he, sub_self]
    have hfx : f (x-y) = 0 := congrFun hz false
    have hlx : l (x-y) = 0 := congrFun hz true
    obtain ⟨a, ha⟩ := planar_kernel_span hd hn hv hf hfx
    rw [← ha, map_smul, hl, smul_eq_mul, mul_one] at hlx
    rw [hlx, zero_smul] at ha
    exact sub_eq_zero.mp ha.symm
  have hs : Function.Surjective T := by
    intro z
    let x := (z false / f w) • w
    have hx : f x = z false := by
      dsimp [x]
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw.ne']
    refine ⟨x + (z true - l x) • v, ?_⟩
    funext i
    cases i
    · rw [h₀, map_add, map_smul f _ v, hf, smul_zero, add_zero, hx]
    · rw [h₁, map_add, map_smul l _ v, hl, smul_eq_mul, mul_one, add_sub_cancel]
  exact ⟨(LinearEquiv.ofBijective T ⟨hi, hs⟩).toContinuousLinearEquiv, h₀, h₁⟩

/-- Transverse projection onto a unit interval, with the left endpoint
excluded at all interior points. -/
theorem adapted_chart (hd : finrank ℝ E = 2) (hv : v ≠ 0)
    (hc : Convex ℝ Ω) (hΩ : IsCompact Ω) (hi : (interior Ω).Nonempty)
    (h : Ω = A + segment ℝ (0:E) v) :
    ∃ (e : E ≃L[ℝ] (Bool → ℝ)) (a : ℝ),
      e v false = 0 ∧ e v true = 1 ∧
      (∀ x ∈ interior Ω, e x false ∈ Ioc a (a+1)) ∧
      (∀ r ∈ Icc a (a+1), ∃ x ∈ A, e x false = r) := by
  let g := InnerProductSpace.toDual ℝ E v
  obtain ⟨w, hw, hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g.toLinearMap)
      (by rw [hd, Module.finrank_self]; norm_num))
  let l := InnerProductSpace.toDual ℝ E w
  have hl : 0 < l w := by
    change 0 < inner ℝ w w
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw')
  have hlv : l v = 0 := by
    change inner ℝ w v = 0
    rw [real_inner_comm]
    exact hw
  have hg : 0 < g v := by
    change 0 < inner ℝ v v
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  obtain ⟨p, hp, hp'⟩ := hΩ.exists_isMinOn (hi.mono interior_subset) l.continuous.continuousOn
  obtain ⟨q, hq, hq'⟩ := hΩ.exists_isMaxOn (hi.mono interior_subset) l.continuous.continuousOn
  have hlow (x : E) (hx : x ∈ interior Ω) : l p < l x := by
    obtain ⟨y, hy, hxy⟩ := interior_lower hl hx
    exact (hp' hy).trans_lt hxy
  let d := l q - l p
  have hd' : 0 < d := sub_pos.mpr
    ((hlow _ hi.choose_spec).trans_le (hq' (interior_subset hi.choose_spec)))
  let f := d⁻¹ • l
  let k := (g v)⁻¹ • g
  have hf (x : E) : f x = d⁻¹ * l x := rfl
  have hfv : f v = 0 := by rw [hf, hlv, mul_zero]
  have hfw : 0 < f w := mul_pos (inv_pos.mpr hd') hl
  have hkv : k v = 1 := inv_mul_cancel₀ hg.ne'
  obtain ⟨e, he, he'⟩ := plane_chart hd hv hfv hfw hkv
  have hqf : f q = f p + 1 := by
    rw [← sub_eq_iff_eq_add', hf, hf, ← mul_sub]
    exact inv_mul_cancel₀ hd'.ne'
  refine ⟨e, f p, (he v).trans hfv, (he' v).trans hkv, ?_, ?_⟩
  · intro x hx
    rw [he, ← hqf, hf, hf, hf]
    exact ⟨mul_lt_mul_of_pos_left (hlow x hx) (inv_pos.mpr hd'),
      mul_le_mul_of_nonneg_left (hq' (interior_subset hx)) (inv_nonneg.mpr hd'.le)⟩
  · intro r hr
    rw [← hqf] at hr
    have him : Convex ℝ (f '' Ω) := hc.linear_image f.toLinearMap
    obtain ⟨x, hx, hrx⟩ := him.ordConnected.out (mem_image_of_mem f hp) (mem_image_of_mem f hq) hr
    rw [h] at hx
    obtain ⟨y, hy, u, hu, rfl⟩ := hx
    rw [segment_eq_image] at hu
    obtain ⟨s, _, rfl⟩ := hu
    refine ⟨y, hy, ?_⟩
    rw [he]
    simpa only [smul_zero, zero_add, map_add, map_smul, hfv, add_zero] using hrx

end KiwiLean.R403.Riesz

