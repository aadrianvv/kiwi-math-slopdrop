import KiwiLean.S0003.PairPrices
import KiwiLean.S0003.LowerSites

/-! Sufficient vacancy prices for the lower fluctuation window.
The expected count is obtained from the size of the retained grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Real MeasureTheory

variable {α Ω M : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω]
  {P : Measure Ω} {X : Ω → ℝ → M} {d : ℕ} {a r A t δ : ℝ}

theorem lower_of_prices {b D B h R k C L : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D) (hB : 0 ≤ B) (hR : 0 ≤ R) (hk : 0 < k)
    (hr : 0 < r) (hh : 0 < h) (step : r/2 ≤ (center d A r - t/2)*h)
    (s : Finset α) (z : α → M) {V : α → Set Ω}
    (vac : ∀ i, V i = vacancy X ((center d A r - t/2) / a) r (z i))
    (meas : ∀ i, MeasurableSet (V i)) (hd : 0 ≤ δ)
    (count : ∀ i ∈ s, ∀ n : ℕ, 1 ≤ n →
      ((s.filter (fun j => dist (z i) (z j) < n*h)).card : ℝ) ≤ D * n^d)
    (outer : ∀ i ∈ s, ((s.filter (fun j => dist (z i) (z j) ≤ L)).card : ℝ) *
      exp (-(b*(center d A r - t/2))) ≤ R)
    (small : δ ≤ 1/4)
    (single : ∀ i ∈ s, |P.real (V i) / exp (-(center d A r - t/2)) - 1| ≤ δ)
    (pair : ∀ i ∈ s, ∀ j ∈ s, dist (z i) (z j) ≤ L →
      P.real (V i ∩ V j) ≤ B * exp (-((center d A r - t/2) +
        b*(center d A r - t/2)*min (dist (z i) (z j)/r) 1)))
    (far : ∀ i ∈ s, ∀ j ∈ s, L < dist (z i) (z j) →
      |P.real (V i ∩ V j) / exp (-(2*(center d A r - t/2))) - 1| ≤ δ)
    (size : 2*k ≤ s.card * exp (-center d A r))
    (const : (D * exp (b/2) * shellCost d (b/2) + R) * (2*B) / k ≤ C) :
    Lower α P X d A r a C t (8*δ) := by
  refine lower_of_sites hb hD (by positivity : 0 ≤ 2*B) hR hk hr hh step s z vac meas
    (by positivity) count outer ?_ ?_ ?_ const
  · intro i hi j hj h
    exact near_prices (by linarith) hB (single i hi) (pair i hi j hj h)
  · intro i hi j hj h
    have H := far i hi j hj h
    rw [two_mul] at H
    exact far_prices small (single i hi) (single j hj) H
  have H := Finset.sum_le_sum fun i hi => price_lower (single i hi)
  rw [Finset.sum_const,nsmul_eq_mul,neg_sub,sub_eq_add_neg (t/2),exp_add] at H
  refine le_trans ?_ H
  have M := mul_le_mul_of_nonneg_right size (exp_pos (t/2)).le
  have N := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1-δ by linarith)
    (show 0 ≤ (s.card:ℝ) * (exp (t/2) * exp (-center d A r)) by positivity)
  linarith

#print axioms lower_of_prices
end KiwiLean.S0003.Tail
