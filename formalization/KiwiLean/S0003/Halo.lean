import KiwiLean.S0003.TileStep

/-! Riemann approximation with a halo of additional grid sites.
The extra sites can be selected arbitrarily near the piece. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open Metric
namespace Arrangement

variable {d : ℕ}

structure Halo (U : Set (Coord d)) (h C : ℝ) (s : Finset (Label d)) : Prop where
  inside : ∀ i, site h i ∈ U → i ∈ s
  near : ∀ i ∈ s, ∃ y ∈ U, dist (site h i) y ≤ C*h

variable {U : Set (Coord d)} {f : Coord d → ℝ} {C : ℝ}
    {ι : Type*} {l : Filter ι} {h : ι → ℝ} {s : ι → Finset (Label d)}
    (p : Tendsto h l (𝓝[>] 0)) (r : ∀ᶠ i in l, Halo U (h i) C (s i))

include p r

lemma halo_support : ∀ᶠ i in l, ∀ x : Coord d, toSite x (h i) ∈ s i →
    ∃ y ∈ U, dist x y ≤ (1+C)*h i := by
  filter_upwards [p.eventually self_mem_nhdsWithin,r] with i hp hi
  intro x hx
  obtain ⟨y,hy,k⟩ := hi.near _ hx
  have H := tile_close hp ((mem_tile hp).mpr (show toSite x (h i) = _ from rfl))
  refine ⟨y,hy,(dist_triangle x (site (h i) (toSite x (h i))) y).trans ?_⟩
  rw [add_mul,one_mul]
  exact add_le_add H k

lemma halo_point (g : ContinuousOn f (closure U)) {x : Coord d} (e : x ∉ frontier U) :
    Tendsto (fun i => tileStep (h i) (s i) f x) l (𝓝 (U.indicator f x)) := by
  by_cases a : x ∈ closure U
  · have j : x ∈ interior U := Classical.byContradiction fun q => e ⟨a,q⟩
    rw [indicator_of_mem (interior_subset j)]
    have H := (site_limit x).comp p
    have B : ∀ᶠ i in l, site (h i) (toSite x (h i)) ∈ U :=
      H.eventually (mem_interior_iff_mem_nhds.mp j)
    have J := (g x a).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨H,
      B.mono (fun _ hx => subset_closure hx)⟩)
    refine J.congr' ?_
    filter_upwards [r,p.eventually self_mem_nhdsWithin,B] with i hi hp hb
    rw [step_at hp,ite_eq_left (hi.inside _ hb)]
    rfl
  rw [indicator_of_notMem (fun hx => a (subset_closure hx))]
  obtain ⟨ε,ep,b⟩ := Metric.mem_nhds_iff.mp
    (isClosed_closure.isOpen_compl.mem_nhds (show x ∈ (closure U)ᶜ from a))
  have J := (p.mono_right nhdsWithin_le_nhds).const_mul (1+C)
  rw [mul_zero] at J
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [p.eventually self_mem_nhdsWithin,halo_support p r,
    J.eventually (gt_mem_nhds ep)] with i hp hi hb
  have H : toSite x (h i) ∉ s i := by
    intro hx
    obtain ⟨y,hy,k⟩ := hi x hx
    have Y : y ∈ ball x ε := mem_ball.mpr (by rw [dist_comm];exact k.trans_lt hb)
    exact b Y (subset_closure hy)
  rw [step_at hp,ite_eq_right H]

lemma halo_bound (B : ℝ) (b : ∀ y ∈ U, ‖y‖ ≤ B) (g : ∀ x, ‖f x‖ ≤ 1) :
    ∀ᶠ i in l, ∀ x, ‖tileStep (h i) (s i) f x‖ ≤
      (closedBall 0 (B+1)).indicator (fun _ : Coord d => (1:ℝ)) x := by
  have J := (p.mono_right nhdsWithin_le_nhds).const_mul (1+C)
  rw [mul_zero] at J
  filter_upwards [p.eventually self_mem_nhdsWithin,halo_support p r,
    J.eventually (gt_mem_nhds one_pos)] with i hp hi hb
  intro x
  rw [step_at hp]
  split
  next hx =>
    obtain ⟨y,hy,k⟩ := hi x hx
    have Y : x ∈ closedBall 0 (B+1) := by
      rw [mem_closedBall,dist_zero_right]
      have L := dist_triangle x y 0
      rw [dist_zero_right,dist_zero_right] at L
      linarith [b y hy]
    rw [indicator_of_mem Y]
    exact g _
  rw [norm_zero]
  exact indicator_nonneg (fun _ _ => one_pos.le) _

theorem halo_riemann [l.IsCountablyGenerated] (k : IsCompact (closure U))
    (e : volume (frontier U) = 0) (m : MeasurableSet U)
    (g : ContinuousOn f (closure U)) (b : ∀ x, ‖f x‖ ≤ 1) :
    Tendsto (fun i => h i ^ d * ∑ j ∈ s i, f (site (h i) j)) l (𝓝 (∫ x in U, f x)) := by
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn (f := id) continuousOn_id
  rw [←integral_indicator m]
  have J : Tendsto (fun i => ∫ x, tileStep (h i) (s i) f x) l
      (𝓝 (∫ x, U.indicator f x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      ((closedBall 0 (B+1)).indicator (fun _ : Coord d => (1:ℝ)))
    · exact Eventually.of_forall fun i => (step_integrable _ _ _).aestronglyMeasurable
    · exact (halo_bound p r B (fun y hy => hB y (subset_closure hy)) b).mono
        fun _ h => Eventually.of_forall h
    · exact (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have H : ∀ᵐ x ∂(volume : Measure (Coord d)), x ∉ frontier U :=
      ae_iff.mpr (by simpa using e)
    exact H.mono fun _ he => halo_point p r g he
  refine J.congr' ?_
  filter_upwards [p.eventually self_mem_nhdsWithin] with i hp
  exact step_integral hp _ _

end Arrangement
end KiwiLean.S0003
