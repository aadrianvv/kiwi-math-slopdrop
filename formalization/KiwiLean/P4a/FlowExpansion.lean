import KiwiLean.P4a.LevelExpansion
import KiwiLean.P4a.PerronExpansion
import KiwiLean.P4a.MolchanExponent

/-! Spectral remainders for a positive killed flow give power savings
for the original-time level-one probability. The resulting exponent is
identified, not assumed, by the continuum Molchan inequalities. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter Real KiwiLean.P4b
open scoped RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {ν : Measure S}
    {T : ℝ → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {h u : Lp ℝ 2 ν} {H : ℝ}

theorem Perron.Flow.spectral_estimate (ht : Perron.Flow T)
    (hh : h ≠ 0) (hu : u ≠ 0)
    (hh₀ : ∀ᵐ x ∂ν, 0 ≤ h x) (hu₀ : ∀ᵐ x ∂ν, 0 ≤ u x) :
    SpectralEstimate (fun s ↦ ⟪h, T s u⟫) := by
  obtain ⟨θ,C,δ,K,_,hc,hd,hk,ha⟩ := ht.expansion hh₀ hh hu₀ hu
  exact ⟨θ,C,δ,K,hc,hd,hk,(eventually_gt_atTop (0 : ℝ)).mono ha⟩

theorem power_saving_of_flow (F : FBM H) (h₀ : 0 < H) (h₁ : H < 1)
    (ht : Perron.Flow T) (hh : h ≠ 0) (hu : u ≠ 0)
    (hh₀ : ∀ᵐ x ∂ν, 0 ≤ h x) (hu₀ : ∀ᵐ x ∂ν, 0 ≤ u x)
    (he : ∀ s, 0 < s → survivalProb F (exp s) = ⟪h, T s u⟫) :
    PowerSaving (survivalProb F) H :=
  power_saving_of_estimate F (fun _ hs ↦ Molchan.exponent F h₀ h₁ hs)
    ((eventually_gt_atTop (0 : ℝ)).mono he) (ht.spectral_estimate hh hu hh₀ hu₀)

#print axioms Perron.Flow.spectral_estimate
#print axioms power_saving_of_flow
end
end KiwiLean.P4a
