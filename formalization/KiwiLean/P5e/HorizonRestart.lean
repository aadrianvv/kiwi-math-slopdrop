import KiwiLean.P5e.HorizonGamma
import KiwiLean.P5e.RestartWindow
import KiwiLean.P5e.StandardEndpoint

/-! Specialization to the canonical continuous-time planar restart
law. In particular, rescaling the observation windows is a theorem,
not a hypothesis of the final lower transfer. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Restart Finset
open scoped NNReal
noncomputable section

theorem rescaled_window (N : ℕ) (x : Restart.Path) :
    Rescaled (fun t ↦ x t) N (normWindow N x) := by
  intro t u hu
  have he : t = (N:ℝ≥0)*time u := by
    apply NNReal.eq
    simpa only [NNReal.coe_mul,NNReal.coe_natCast,time_coe] using hu
  rw [normWindow_apply,NNReal.coe_natCast,he]

abbrev planarLaw : Measure Restart.Path := Law (wiener Pieces.unitCov)

theorem restarted_gamma {F : Restart.Path → ℕ → ℕ} {T τ : ℕ → Restart.Path → ℝ}
    {C ε : ℝ} (hε : 0 < ε)
    (hlaw : ∀ i, IdentDistrib (τ 0) (τ i) planarLaw planarLaw)
    (ht : ∀ i, Measurable (τ i))
    (hs : ∀ u : ℝ, 1 ≤ u → planarLaw.real {x | u < τ 0 x} ≤ C / u^(1/3:ℝ))
    (hd : ∀ k, ∀ᵐ x ∂planarLaw, T k x = ∑ i ∈ range k, τ i x)
    (hf : ∀ k, Measurable (fun x ↦ F x k))
    (ha : ∀ k, ∀ᵐ x ∂planarLaw, RewardWitness (fun t ↦ x t) (T k x) (F x k))
    (hc : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ x, min (F x k:ℝ) H ∂planarLaw) / H) :
    (1+ε)/3 ≤ gamma (wiener Pieces.unitCov) := by
  refine anchored_gamma (Y := fun x : Restart.Path ↦ fun t ↦ x t)
    (stream_iid Pieces.unitCov) (wiener_spec Pieces.unitCov) hε hlaw ht hs hd hf ha ?_ hc
  intro N hN
  exact ⟨normWindow N,normWindow_law (wiener_spec Pieces.unitCov)
    (show (0:ℝ≥0) < N by positivity),ae_of_all _ (rescaled_window N)⟩

#print axioms restarted_gamma
end
end KiwiLean.P5e.Bonus
