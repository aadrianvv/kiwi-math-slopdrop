import KiwiLean.P5e.DirectReward
import KiwiLean.P5e.DirectPowers
import KiwiLean.P5e.HorizonStop

/-! Strict improvement for centered isotropic walks, including ordinary
signed-axis walks. The argument does not assume the comparison lemma
making certificates sharp at the optimal Brownian exponent. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Restart Filter
open scoped NNReal ENNReal
noncomputable section

variable {τ : Restart.Path → ℝ≥0∞} {C ε : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD 2} {c : ℝ}

theorem stop_certificates (hε : 0 < ε) (ht : Stop τ)
    (hf : ∀ᵐ x ∂planarLaw, τ x ≠ ∞)
    (hs : ∀ u : ℝ, 1 ≤ u → planarLaw.real {x | u < (τ x).toReal} ≤ C / u^(1/3:ℝ))
    (hc : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ x, min (score x 0 (clock τ x k):ℝ) H ∂planarLaw) / H) :
    ∀ a : ℝ, 0 ≤ a → a < (1+ε)/3 → Certified (wiener KiwiLean.P5e.Pieces.unitCov) 2 a := by
  let S := KiwiLean.P5e.Pieces.unitCov
  refine reward_certificates (F := fun x k ↦ score x 0 (clock τ x k))
    (T := fun k x ↦ (clock τ x k:ℝ)) (Y := fun x : Restart.Path ↦ fun t ↦ x t)
    (stream_iid S) (wiener_spec S) hε (elapsed_law (wiener_spec S) ht hf)
    (elapsed_meas ht) hs (fun k ↦ ae_of_all _ (clock_real τ k)) ?_
    (fun k ↦ ae_of_all _ fun x ↦ score_witness x (clock τ x k)) ?_ hc
  · intro k
    exact measurable_score (s := fun _ ↦ 0) measurable_id measurable_const (clock_meas ht k)
  · intro N hN
    exact ⟨normWindow N,normWindow_law (wiener_spec S)
      (show (0:ℝ≥0) < N by positivity),ae_of_all _ (rescaled_window N)⟩

theorem stop_walk_powers (hε : 0 < ε) (ht : Stop τ)
    (hf : ∀ᵐ x ∂planarLaw, τ x ≠ ∞)
    (hs : ∀ u : ℝ, 1 ≤ u → planarLaw.real {x | u < (τ x).toReal} ≤ C / u^(1/3:ℝ))
    (hc : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ x, min (score x 0 (clock τ x k):ℝ) H ∂planarLaw) / H)
    (h : WalkIID X (P : Measure Ω)) (hp : 0 < c)
    (he : stepCovariance X (P : Measure Ω) = c • KiwiLean.P5e.Pieces.unitCov) :
    WalkLowerPowers P X ((1+ε)/3) :=
  isotropic_lower_of_certificates h hp he (stop_certificates hε ht hf hs hc)

theorem stop_simple_power {Y : Ω → ℕ → Simple.Direction 2}
    (hε : 0 < ε) (ht : Stop τ)
    (hf : ∀ᵐ x ∂planarLaw, τ x ≠ ∞)
    (hs : ∀ u : ℝ, 1 ≤ u → planarLaw.real {x | u < (τ x).toReal} ≤ C / u^(1/3:ℝ))
    (hc : ∀ j : ℕ, let k : ℕ := 3^j; let H := (k:ℝ)^(1+ε)
      1/4 ≤ (∫ x, min (score x 0 (clock τ x k):ℝ) H ∂planarLaw) / H)
    (hm : Measurable Y) (hi : iIndepFun (fun n ω ↦ Y ω n) (P : Measure Ω))
    (hd : ∀ n, HasLaw (fun ω ↦ Y ω n) (Simple.directions 2) (P : Measure Ω)) :
    ∀ᵐ ω ∂(P : Measure Ω), ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(1/3+ε/6) < strictLis n (Simple.steps Y ω) ∧
        (n:ℝ)^(1/3+ε/6) < weakLis n (Simple.steps Y ω) := by
  have hh := stop_walk_powers hε ht hf hs hc (Simple.iid hm hi hd)
    (show 0 < (↑(2:ℕ):ℝ)⁻¹ by positivity) (Simple.covariance (Y := Y) (hd 0))
  filter_upwards [hh.2] with ω hω
  exact hω (1/3+ε/6) (by linarith)

#print axioms stop_certificates
#print axioms stop_walk_powers
#print axioms stop_simple_power
end
end KiwiLean.P5e.Bonus
