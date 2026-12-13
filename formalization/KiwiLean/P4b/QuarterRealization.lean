import KiwiLean.P4b.FBMWindow
import KiwiLean.P4b.LampertiUnique
import KiwiLean.P4b.QuarterAssembly

/-! Identification at the midpoint from the Brownian block estimates.
Only one realization is required, on a separate probability space. -/
namespace KiwiLean.P4b
open Real MeasureTheory Set Quarter
noncomputable section

universe u v

theorem StationaryRates.quarter_of_blocks {θ : ℝ → ℝ} (hθ : StationaryRates.{u} θ)
    (F : FBM.{v} (1/2)) {α : ℝ} (ha : 0 < α)
    (hh : Prepends (fun ω t ↦ F.B t ω) F.area F.μ α)
    (hf : Factorizes (fun ω t ↦ F.B t ω) F.area F.μ)
    (ht : SmallTails (fun ω t ↦ F.B t ω) F.area F.μ) :
    θ (1/2) = 1/4 := by
  have hh₀ : (0:ℝ) < 1/2 := by norm_num
  have hh₁ : (1:ℝ)/2 < 1 := by norm_num
  let L := F.toLamperti hh₀
  let p := survival L.samples L.μ
  have hw : Windows F.area F.μ p := fun _ _ hr hT ↦ F.area_window hh₀ hr hT
  have hm (t : ℝ) (ht : 0 ≤ t) : Measurable (fun ω ↦ F.area ω t) := by
    rcases ht.eq_or_lt with rfl | ht
    · simp
    exact F.area_measurable ht
  have hp (T : ℝ) : 0 < p T := by
    refine (L.survival_pos hh₀ hh₁ (le_max_right T 0)).trans_le ?_
    exact measureReal_mono (fun _ hx t ht ↦ hx t ⟨ht.1,ht.2.trans (le_max_left _ _)⟩)
  exact Quarter.exponent F.measurable hm F.area_continuous ha hh hw hf ht hp
    (hθ.at_law ⟨hh₀,hh₁⟩ L).2

#print axioms StationaryRates.quarter_of_blocks
end
end KiwiLean.P4b
