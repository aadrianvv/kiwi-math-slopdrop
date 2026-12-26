import KiwiLean.R033.SignedLaplaceWindow
import KiwiLean.R033.WindowSelectedMixing

/-! Continuity tests on the entire signed-frequency function decorrelate
from arbitrary remote suffix events and auxiliary selections. The null
boundary is tested after continuation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem signed_price_limit {M : ℝ} (p : WindowTilt F P 0 l K g M)
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (nb : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier B) = 0) :
    Tendsto (fun n => (P n : Measure ReverseHistory).real (reverseSignedAt 0 ⁻¹' B)) atTop
      (𝓝 ((μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)).real B)) := by
  have H := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (p.signed_weak weak 0) nb)
  change Tendsto (fun n => ((P n).map (reverseSignedAt 0) : Measure C(ℝ,ℝ)).real B) _ _ at H
  simp only [measureReal_def,ProbabilityMeasure.map_apply' _
    (reverseSignedAt_meas 0).aemeasurable mb] at H ⊢
  exact H

theorem WindowHistories.signed_mixing (p : WindowHistories F P 0 l K g)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {A : ℕ → Set ReverseHistory} (remote : RemoteEvents A)
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (nb : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier B) = 0) :
    Tendsto (fun n => (P n : Measure ReverseHistory).real (reverseSignedAt 0 ⁻¹' B ∩ A n) -
      (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)).real B *
        (P n : Measure ReverseHistory).real (A n)) atTop (𝓝 0) := by
  obtain ⟨C,cn,price⟩ := reverseWindow_posterior F
  have bound : WindowHeightBound F C := fun wide cover _ cg gp j _ => price wide cover cg gp j
  have q := p.tilt (by norm_num : (1:ℝ) ≤ 2)
  have tilt := q.tendsto (p.twice remote) cf fp agree cn bound strictMono_id weak
  exact twiceEvent_mixing_of_prices (reverseSignedAt_meas 0 mb)
    (signed_price_limit q weak mb nb) (signed_price_limit (p.twice remote) tilt mb nb)

theorem WindowHistories.signed_selected_mixing (p : WindowHistories F P 0 l K g)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic 0, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {m : ℕ → ℕ} (big : Tendsto m atTop atTop)
    {B : Set C(ℝ,ℝ)} (mb : MeasurableSet B)
    (nb : (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)) (frontier B) = 0)
    {x y : ℕ → ℝ} (select : ∀ r d : ℝ, ∀ᶠ n in atTop, ∃ E : Set C(ℝ,ℝ), MeasurableSet E ∧
      r * x n - d * y n ≤ r * (P n : Measure ReverseHistory).real
        (reverseSignedAt 0 ⁻¹' B ∩ reverseAt (m n) ⁻¹' E)
        - d * (P n : Measure ReverseHistory).real (reverseAt (m n) ⁻¹' E)) :
    Tendsto (fun n => x n - (μ.map (reverseSignedAt 0) : Measure C(ℝ,ℝ)).real B * y n)
      atTop (𝓝 0) := by
  exact remote_selected_mixing big (fun remote =>
    p.signed_mixing cf fp agree weak remote mb nb) select

#print axioms WindowHistories.signed_selected_mixing
end KiwiLean.R033
