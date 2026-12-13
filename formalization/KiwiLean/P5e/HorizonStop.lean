import KiwiLean.P5e.HorizonRestart
import KiwiLean.P5e.DurationRestart
import KiwiLean.P5e.AnchorMeas
import KiwiLean.P5e.AnchorWitness

/-! No iid, time-normalization, witness-selection or score-measurability
hypotheses are needed in this form of the lower transfer. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Restart
open scoped NNReal ENNReal
noncomputable section

theorem stop_gamma {τ : Restart.Path → ℝ≥0∞} {C ε : ℝ} (hε : 0 < ε)
    (ht : Stop τ) (hf : ∀ᵐ x ∂planarLaw, τ x ≠ ∞)
    (hs : ∀ u : ℝ, 1 ≤ u → planarLaw.real {x | u < (τ x).toReal} ≤ C / u^(1/3:ℝ))
    (hc : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ x, min (score x 0 (clock τ x k):ℝ) H ∂planarLaw) / H) :
    (1+ε)/3 ≤ gamma (wiener KiwiLean.P5e.Pieces.unitCov) := by
  refine restarted_gamma (F := fun x k ↦ score x 0 (clock τ x k))
    (T := fun k x ↦ (clock τ x k:ℝ)) hε
    (elapsed_law (wiener_spec KiwiLean.P5e.Pieces.unitCov) ht hf)
    (elapsed_meas ht) hs (fun k ↦ ae_of_all _ (clock_real τ k)) ?_
    (fun k ↦ ae_of_all _ fun x ↦ score_witness x (clock τ x k)) hc
  intro k
  exact score_measurable.comp
    (measurable_id.prodMk (measurable_const.prodMk (clock_meas ht k)))

#print axioms stop_gamma
end
end KiwiLean.P5e.Bonus
