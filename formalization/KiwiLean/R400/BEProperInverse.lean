import KiwiLean.R400.BECompactEndsFromAffine
import KiwiLean.R400.BEWallReflection

/-!
# Continuity of the inverse BE chart up to all finite sides

The actual compact chart is bijective on the closed half-plane and
tends to the missing vertex at infinity. Near an ordinary target point,
the latter limit bounds all preimages. We can therefore separate the
image of the compact part outside any prescribed source neighborhood.
-/

namespace KiwiLean.R400.BEProperInverse

open Complex Set Filter Topology Bornology Function Metric
open BECompactQuadrilateral BEJordanBoundary BEFiniteFrontier ReflectedSlit
open BEWallReflection BECuspCharts
open scoped Topology

noncomputable section

theorem inverse_continuous {D Y : Set ℂ} {f : ℂ → ℂ}
    (closed : IsClosed D) (cont : ContinuousOn f D) (bij : BijOn f D (Y \ {0}))
    (atInfinity : Tendsto f (cobounded ℂ ⊓ 𝓟 D) (𝓝 0)) :
    ContinuousOn (invFunOn f D) (Y \ {0}) := by
  intro y hy
  let g := invFunOn f D
  have pos := norm_pos_iff.mpr (show y ≠ 0 from hy.2)
  have outside : ∀ᶠ z in cobounded ℂ, z ∈ D → ‖f z‖ < ‖y‖ / 2 := by
    apply eventually_inf_principal.mp
    exact atInfinity.norm.eventually (gt_mem_nhds (by rw [norm_zero]; positivity))
  obtain ⟨R, _, far⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp outside
  apply _root_.tendsto_nhds.mpr
  intro V openV gx
  let K := (closedBall (0:ℂ) R ∩ D) \ V
  have compact : IsCompact K :=
    ((isCompact_closedBall (0:ℂ) R).inter_right closed).diff openV
  have kc := compact.image_of_continuousOn (cont.mono (show K ⊆ D from fun _ hz => hz.1.2))
  have miss : y ∉ f '' K := by
    rintro ⟨z, hz, eq⟩
    have e : g y = z := eq ▸ bij.invOn_invFunOn.1 hz.1.2
    exact hz.2 (e ▸ gx)
  have lower : ∀ᶠ w in 𝓝 y, ‖y‖ / 2 < ‖w‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (by exact half_lt_self pos))
  filter_upwards [eventually_mem_nhdsWithin,
    (kc.isClosed.isOpen_compl.eventually_mem miss).filter_mono nhdsWithin_le_nhds,
    lower.filter_mono nhdsWithin_le_nhds] with w hw avoid large
  have inside : g w ∈ D := bij.surjOn.mapsTo_invFunOn hw
  have value : f (g w) = w := bij.invOn_invFunOn.2 hw
  have bound : ‖g w‖ ≤ R := by
    by_contra! h
    have v := far (x := g w) h.le inside
    rw [value] at v
    exact v.not_ge large.le
  by_contra h
  exact avoid ⟨g w, ⟨⟨by rwa [mem_closedBall, dist_zero_right], inside⟩, h⟩, value⟩

private theorem above_height {z : ℂ} (hz : z ∈ tile) :
    0 ≤ z.re ∧ z.re ≤ 2 ∧ lowerHeight z.re ≤ z.im := by
  have hi : 0 < z.im := hz.1
  refine ⟨hz.2 .left, sub_nonneg.mp (hz.2 .right), ?_⟩
  have normPos := Complex.normSq_pos.mpr (show z ≠ 0 from by intro e; simp [e] at hi)
  have e : 0 ≤ 1 + (halfTurn z).re := hz.2 .arc
  rw [halfTurn, neg_re, inv_re, ← sub_eq_add_neg, sub_nonneg, div_le_iff₀ normPos,
    one_mul, normSq_apply] at e
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hi.le, by nlinarith⟩

theorem epigraph_subset_closure : closedEpigraph ⊆ closure quadrilateral := by
  intro z hz
  obtain ⟨left, right, high⟩ := hz
  let x (t : ℝ) := (1-t)*z.re + t
  let y (t : ℝ) := lowerHeight (x t) + (z.im - lowerHeight z.re) + t
  let q (t : ℝ) : ℂ := ⟨x t, y t⟩
  have cont : Continuous q := by
    have e : q = fun t => (x t:ℂ) + (y t:ℂ) * I := funext fun t => (re_add_im (q t)).symm
    rw [e]
    unfold y x lowerHeight
    fun_prop
  have zero : q 0 = z := by
    apply Complex.ext <;> simp [q, x, y]
  have tend : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 z) := by
    have h := cont.continuousWithinAt (x := 0) (s := Ioi 0)
    rw [ContinuousWithinAt, zero] at h
    exact h
  apply mem_closure_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : Iio (1:ℝ) ∈ 𝓝 (0:ℝ))
      |>.filter_mono nhdsWithin_le_nhds] with t hp hl
  have t0 : 0 < t := hp
  have t1 : t < 1 := hl
  rw [mem_quadrilateral_iff_epigraph]
  change 0 < x t ∧ x t < 2 ∧ lowerHeight (x t) < y t
  refine ⟨?_, ?_, ?_⟩
  · unfold x; nlinarith
  · unfold x; nlinarith
  · unfold y; linarith

theorem tile_subset_closure : tile ⊆ closure quadrilateral :=
  fun _ hz => epigraph_subset_closure (above_height hz)

theorem compactify_target : MapsTo compactify tile (closure compactDomain \ {0}) := by
  intro z hz
  have nz : z + I ≠ 0 := by
    intro eq
    have hi : 0 < z.im := hz.1
    have bad := congrArg Complex.im eq
    simp at bad
    linarith
  have c : ContinuousAt compactify z := (continuousAt_id.add continuousAt_const).inv₀ nz
  exact ⟨mem_closure_image c (tile_subset_closure hz), inv_ne_zero nz⟩

theorem compactify_cont : ContinuousOn compactify tile := by
  intro z hz
  have nz : z + I ≠ 0 := by
    intro eq
    have hi : 0 < z.im := hz.1
    have bad := congrArg Complex.im eq
    simp at bad
    linarith
  exact ((continuousAt_id.add continuousAt_const).inv₀ nz).continuousWithinAt

end
end KiwiLean.R400.BEProperInverse
