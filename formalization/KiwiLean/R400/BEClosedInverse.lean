import KiwiLean.R400.BETileInverse
import KiwiLean.R400.BESectionRegular

/-!
# Inverting the normalized BE chart, including the horizontal seam

This is the finite point inverse, before reflection. Both the endpoints
of the horizontal interval and the cusp vertex are retained here.
-/

namespace KiwiLean.R400.BEClosedInverse

open Complex Set Filter Topology Bornology Function
open BECompactQuadrilateral BEJordanBoundary BEFiniteFrontier ReflectedSlit
open BECuspCharts BEOrderedNormalization BEProperInverse BETileInverse
open scoped Topology

noncomputable section

structure Data (a : ℝ) (φ : NormalizedQuadrilateral a) (G : ℂ → ℂ) : Prop where
  continuous : ContinuousOn G closedEpigraph
  toUpper : MapsTo G closedEpigraph closedUpper
  inside : MapsTo G quadrilateral upperHalf
  proj : ∀ w ∈ closedEpigraph, φ.chart (G w) = w
  pre : ∀ z ∈ closedUpper, G (φ.chart z) = z
  left : ∀ x : ℝ, x < -a → φ.chart (x:ℂ) ∈ slitSide ∧ (φ.chart (x:ℂ)).re = 0
  cusp : φ.chart ((-a:ℝ):ℂ) = 0
  round : ∀ x : ℝ, -a < x → x < -1 →
    φ.chart (x:ℂ) ∈ slitSide ∧ normSq (φ.chart (x:ℂ) - 1/2) = 1/4
  tip : φ.chart ((-1:ℝ):ℂ) = 1
  base : ∀ x : ℝ, -1 < x → x < 1 →
    (φ.chart (x:ℂ)).im = 0 ∧ 1 < (φ.chart (x:ℂ)).re ∧ (φ.chart (x:ℂ)).re < 2
  corner : φ.chart ((1:ℝ):ℂ) = 2
  right : ∀ x : ℝ, 1 < x → φ.chart (x:ℂ) ∈ slitSide ∧ (φ.chart (x:ℂ)).re = 2

theorem quad_subset : quadrilateral ⊆ closedEpigraph := by
  intro w hw
  obtain ⟨hl, hr, h⟩ := (mem_quadrilateral_iff_epigraph w).mp hw
  exact ⟨hl.le, hr.le, h.le⟩

theorem Data.analytic {a : ℝ} {φ : NormalizedQuadrilateral a} {G : ℂ → ℂ}
    (d : Data a φ G) : AnalyticOnNhd ℂ G quadrilateral := by
  intro w hw
  have inv := d.proj _ (quad_subset hw)
  have an := φ.analytic _ (d.inside hw)
  have start : G (φ.chart (G w)) = G w := congrArg G inv
  have cont : ∀ᶠ y in 𝓝 (φ.chart (G w)), ContinuousAt G y := by
    rw [inv]
    filter_upwards [quadrilateral_isOpen.mem_nhds hw] with y hy
    exact (d.continuous.mono quad_subset).continuousAt (quadrilateral_isOpen.mem_nhds hy)
  have sec : φ.chart ∘ G =ᶠ[𝓝 (φ.chart (G w))] id := by
    rw [inv]
    filter_upwards [quadrilateral_isOpen.mem_nhds hw] with y hy
    exact d.proj _ (quad_subset hy)
  have h := BESectionRegular.analytic_section an start cont sec
  rwa [inv] at h

private theorem finite_denom {z : ℂ} (hz : z ∈ closedEpigraph) : z + I ≠ 0 := by
  have hi : 0 ≤ z.im := (Real.sqrt_nonneg _).trans hz.2.2
  intro eq
  have bad := congrArg Complex.im eq
  simp at bad
  linarith

private theorem target :
    MapsTo compactify closedEpigraph (closure compactDomain \ {0}) := by
  intro z hz
  have c : ContinuousAt compactify z := (continuousAt_id.add continuousAt_const).inv₀ (finite_denom hz)
  exact ⟨mem_closure_image c (epigraph_subset_closure hz), inv_ne_zero (finite_denom hz)⟩

theorem exists_data {b₀ b₁ b₂ : ℝ} (h₁ : b₁ < b₂) (F : OrderedChart b₀ b₁ b₂)
    {f : ℂ → ℂ} (hc : ContinuousOn f closedUpper)
    (hi : BijOn f upperHalf compactDomain)
    (bij : BijOn f closedUpper (closure compactDomain \ {0}))
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 closedUpper) (𝓝 0))
    (eq : F.chart = undo ∘ f)
    (hleft : F.chart (b₁:ℂ) = 1) (hright : F.chart (b₂:ℂ) = 2)
    (hmid : ∀ t : ℝ, b₁ < t → t < b₂ → 1 < (F.chart (t:ℂ)).re ∧ (F.chart (t:ℂ)).re < 2)
    (bottom : ∀ t : ℝ, b₁ ≤ t → t ≤ b₂ → (F.chart (t:ℂ)).im = 0) :
    ∃ G : ℂ → ℂ, Data (parameter b₀ b₁ b₂) (normalize h₁ F) G := by
  let G := unAffine b₁ b₂ ∘ invFunOn f closedUpper ∘ compactify
  have anti (w : ℂ) :
      affine b₁ b₂ (G w) = invFunOn f closedUpper (compactify w) := aff_undo h₁ _
  have mono := affine_real_strictMono h₁
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ca : Continuous (unAffine b₁ b₂) := by unfold unAffine; fun_prop
    have closed : IsClosed closedUpper := isClosed_le continuous_const Complex.continuous_im
    have cc : ContinuousOn compactify closedEpigraph := fun _ hz =>
      ((continuousAt_id.add continuousAt_const).inv₀ (finite_denom hz)).continuousWithinAt
    exact ca.comp_continuousOn ((inverse_continuous closed hc bij hinf).comp cc target)
  · intro w hw
    have pre := bij.surjOn.mapsTo_invFunOn (target hw)
    change 0 ≤ (invFunOn f closedUpper (compactify w)).im at pre
    rw [← anti w, affine_im] at pre
    exact nonneg_of_mul_nonneg_right pre (slope_pos h₁)
  · intro w hw
    obtain ⟨v, hv, e⟩ := hi.surjOn (show compactify w ∈ compactDomain from ⟨w, hw, rfl⟩)
    have pre : v ∈ closedUpper := (show 0 < v.im from hv).le
    have pos : 0 < (affine b₁ b₂ (G w)).im := by
      rw [anti w, ← e, bij.invOn_invFunOn.1 pre]
      exact hv
    rw [affine_im] at pos
    exact pos_of_mul_pos_right pos (slope_pos h₁).le
  · intro w hw
    change F.chart (affine b₁ b₂ (G w)) = w
    rw [anti w, eq, comp_apply, bij.invOn_invFunOn.2 (target hw), undo_compactify]
  · intro z hz
    have hu : affine b₁ b₂ z ∈ closedUpper := by
      change 0 ≤ (affine b₁ b₂ z).im
      rw [affine_im]
      exact mul_nonneg (slope_pos h₁).le hz
    change unAffine b₁ b₂ (invFunOn f closedUpper (compactify (F.chart (affine b₁ b₂ z)))) = z
    rw [eq, comp_apply, compactify_undo, bij.invOn_invFunOn.1 hu, undo_aff h₁]
  · intro x hx
    simp only [BEOrderedNormalization.normalize, comp_apply, affine_real]
    exact F.left _ ((mono hx).trans_eq (affine_minus_parameter h₁))
  · simp only [BEOrderedNormalization.normalize, comp_apply, affine_real, affine_minus_parameter h₁, F.atLeftCusp]
  · intro x lo hi
    simp only [BEOrderedNormalization.normalize, comp_apply, affine_real]
    exact F.round _ ((affine_minus_parameter h₁).symm.trans_lt (mono lo))
      ((mono hi).trans_eq (affine_minus_one b₁ b₂))
  · simp only [BEOrderedNormalization.normalize, comp_apply, affine_real, affine_minus_one, hleft]
  · intro x lo hi
    simp only [BEOrderedNormalization.normalize, comp_apply, affine_real]
    have left := (affine_minus_one b₁ b₂).symm.trans_lt (mono lo)
    have right := (mono hi).trans_eq (affine_one b₁ b₂)
    exact ⟨bottom _ left.le right.le, hmid _ left right⟩
  · simp only [BEOrderedNormalization.normalize, comp_apply, affine_real, affine_one, hright]
  · intro x hx
    simp only [BEOrderedNormalization.normalize, comp_apply, affine_real]
    exact F.right _ ((affine_one b₁ b₂).symm.trans_lt (mono hx))

end
end KiwiLean.R400.BEClosedInverse
