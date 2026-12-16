import KiwiLean.R400.BEOrderedChartFromCompact
import Mathlib.Analysis.Normed.Field.Lemmas

namespace KiwiLean.R400.BECompactEndsFromAffine
open Complex Set Filter Topology Bornology
open BECompactQuadrilateral BEFiniteFrontier BEOrderedNormalization BECuspCharts ReflectedSlit
noncomputable section

private theorem affineHalf_closed {b₁ b₂ : ℝ} (h : b₁ < b₂) :
    MapsTo (affine b₁ b₂ ∘ halfTurn) closedUpper closedUpper := by
  intro z hz
  change 0 ≤ (affine b₁ b₂ (halfTurn z)).im
  rw [affine_im, halfTurn_im]
  exact mul_nonneg (slope_pos h).le (div_nonneg hz (Complex.normSq_nonneg _))

private theorem affineHalf_tendsto_infty {b₁ b₂ : ℝ} (h : b₁ < b₂) :
    Tendsto (affine b₁ b₂ ∘ halfTurn) (𝓝[upperPuncture 0] (0 : ℂ))
      (cobounded ℂ ⊓ 𝓟 closedUpper) := by
  let s : ℂ := (slope b₁ b₂ : ℂ)
  let c : ℂ := (center b₁ b₂ : ℂ)
  have sn : s ≠ 0 := Complex.ofReal_ne_zero.mpr (slope_pos h).ne'
  let k := fun u : ℂ => c * u - s
  have kc : Continuous k := by unfold k; fun_prop
  have k0 : k 0 = -s := by simp [k]
  have nk : k 0 ≠ 0 := by rw [k0]; exact neg_ne_zero.mpr sn
  have kl : Tendsto k (𝓝[upperPuncture 0] (0 : ℂ)) (𝓝 (k 0)) :=
    kc.continuousAt.continuousWithinAt
  have kn : ∀ᶠ u in 𝓝[upperPuncture 0] (0 : ℂ), k u ≠ 0 :=
    kl.eventually (eventually_ne_nhds nk)
  have mem : ∀ᶠ u in 𝓝[upperPuncture 0] (0 : ℂ), u ∈ upperPuncture 0 :=
    eventually_mem_nhdsWithin
  have un : ∀ᶠ u in 𝓝[upperPuncture 0] (0 : ℂ), u ≠ 0 := mem.mono fun _ hu => hu.2
  have rat : Tendsto (fun u : ℂ => u / k u) (𝓝[upperPuncture 0] (0 : ℂ)) (𝓝 0) := by
    change Tendsto ((id : ℂ → ℂ) / k) _ _
    simpa only [zero_div] using (tendsto_id.mono_left nhdsWithin_le_nhds).div kl nk
  have ratn : Tendsto (fun u : ℂ => u / k u) (𝓝[upperPuncture 0] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_inf.mpr ⟨rat, tendsto_principal.mpr (by
      filter_upwards [kn, un] with u hu hn
      exact div_ne_zero hn hu)⟩
  have grow := tendsto_inv₀_nhdsNE_zero.comp ratn
  apply tendsto_inf.mpr
  refine ⟨grow.congr' ?_, tendsto_principal.mpr (mem.mono fun _ hu => affineHalf_closed h hu.1)⟩
  filter_upwards [kn, un] with u hu hn
  change (u / k u)⁻¹ = s * -u⁻¹ + c
  rw [inv_div]
  unfold k
  field_simp
  ring

private theorem affineHalf_at_finite {b₀ b₁ b₂ : ℝ} (h : b₁ < b₂)
    (_ha : 1 < parameter b₀ b₁ b₂) :
    affine b₁ b₂ (halfTurn (finiteMark (parameter b₀ b₁ b₂))) = (b₀ : ℂ) := by
  let a := parameter b₀ b₁ b₂
  have h1 : (1 / a : ℝ)⁻¹ = a := by rw [one_div, inv_inv]
  change affine b₁ b₂ (-((↑(1 / a : ℝ)) : ℂ)⁻¹) = (b₀ : ℂ)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, h1, affine_real, affine_minus_parameter h]

/-- Both genuine compactified cusp limits survive positive affine normalization. -/
theorem compact_boundary {b₀ b₁ b₂ : ℝ} (h₀ : b₀ < b₁) (h₁ : b₁ < b₂)
    {f : ℂ → ℂ} (hc : ContinuousOn f closedUpper)
    (hinf : Tendsto f (cobounded ℂ ⊓ 𝓟 closedUpper) (𝓝 0))
    (F : OrderedChart b₀ b₁ b₂) (eq : F.chart = undo ∘ f) :
    CompactBoundaryData (normalize h₁ F) := by
  let a := parameter b₀ b₁ b₂
  have apos : 1 < a := parameter_gt_one h₀ h₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hm : (fun y : ℝ => slope b₁ b₂ * y + center b₁ b₂) x < b₀ := by
      have hh := affine_real_strictMono h₁ hx
      dsimp only at hh
      rw [affine_minus_parameter h₁] at hh
      exact hh
    change (F.chart (affine b₁ b₂ (x : ℂ))).re = 0
    rw [affine_real]
    exact (F.left _ hm).2
  · intro x hx
    have hm : b₂ < (fun y : ℝ => slope b₁ b₂ * y + center b₁ b₂) x := by
      have hh := affine_real_strictMono h₁ hx
      dsimp only at hh
      rw [affine_one b₁ b₂] at hh
      exact hh
    change (F.chart (affine b₁ b₂ (x : ℂ))).re = 2
    rw [affine_real]
    exact (F.right _ hm).2
  · intro x hx hx'
    have hm : b₀ < (fun y : ℝ => slope b₁ b₂ * y + center b₁ b₂) x := by
      have hh := affine_real_strictMono h₁ hx
      dsimp only at hh
      rw [affine_minus_parameter h₁] at hh
      exact hh
    have hM : (fun y : ℝ => slope b₁ b₂ * y + center b₁ b₂) x < b₁ := by
      have hh := affine_real_strictMono h₁ hx'
      dsimp only at hh
      rw [affine_minus_one b₁ b₂] at hh
      exact hh
    change Complex.normSq (F.chart (affine b₁ b₂ (x : ℂ)) - 1/2) = 1/4
    rw [affine_real]
    exact (F.round _ hm hM).2
  · exact (hinf.comp (affineHalf_tendsto_infty h₁)).congr (by
      intro u
      change f (affine b₁ b₂ (halfTurn u)) = compactify (F.chart (affine b₁ b₂ (halfTurn u)))
      rw [eq, Function.comp_apply, compactify_undo])
  · have nz : finiteMark a ≠ 0 := Complex.ofReal_ne_zero.mpr
      (div_ne_zero (by norm_num) (by linarith only [apos]))
    have ca : Continuous (affine b₁ b₂) := by unfold affine; fun_prop
    have atMark : affine b₁ b₂ (halfTurn (finiteMark a)) = (b₀ : ℂ) :=
      affineHalf_at_finite h₁ apos
    have source : ContinuousWithinAt (affine b₁ b₂ ∘ halfTurn) (upperPuncture (finiteMark a))
        (finiteMark a) :=
      (ca.continuousAt.comp ((continuousAt_inv₀ nz).neg)).continuousWithinAt
    have fc : ContinuousWithinAt f closedUpper ((affine b₁ b₂ ∘ halfTurn) (finiteMark a)) := by
      rw [Function.comp_apply, atMark]
      exact hc _ (by simp [closedUpper])
    have lim := fc.comp source ((affineHalf_closed h₁).mono_left (fun _ hz => hz.1))
    have value : f (affine b₁ b₂ (halfTurn (finiteMark a))) = (I : ℂ)⁻¹ := by
      rw [atMark]
      have hp := congrArg compactify F.atLeftCusp
      rw [eq, Function.comp_apply, compactify_undo] at hp
      simpa [compactify] using hp
    change Tendsto (f ∘ (affine b₁ b₂ ∘ halfTurn)) (𝓝[upperPuncture (finiteMark a)] (finiteMark a))
      (𝓝 (f (affine b₁ b₂ (halfTurn (finiteMark a))))) at lim
    rw [value] at lim
    exact lim.congr (by
      intro u
      change f (affine b₁ b₂ (halfTurn u)) = compactify (F.chart (affine b₁ b₂ (halfTurn u)))
      rw [eq, Function.comp_apply, compactify_undo])

end
end KiwiLean.R400.BECompactEndsFromAffine
