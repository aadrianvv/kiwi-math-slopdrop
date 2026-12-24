import KiwiLean.R404.ReservoirLocalLimit
import KiwiLean.R404.ReservoirRetainedTailCount

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Complex Finset
open scoped ENNReal BigOperators Topology ProbabilityTheory

namespace KiwiLean.R404
variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (ν : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (ν k i)]

theorem reservoir_scaled_mass_of_centered_moments_count
    (c : ∀ k, ι k → ℝ) (n : ℕ → ℕ) (s L : ℕ → ℝ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (anchor : ∀ k, ι k) (g : ℝ → ℝ) (hg : Integrable g)
    {a B C q M : ℝ} (ha : 0 < a) (hB : 0 < B) (hq : 0 ≤ q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hs : ∀ k, 0 < s k) (hL : ∀ k, 0 < L k) (hπ : ∀ k, 1 ≤ Real.pi * L k)
    (hdiv : Tendsto s atTop atTop)
    (hcard : ∀ k, Fintype.card (ι k) = m k+1)
    (hsize : ∀ k, (s k)^2 ≤ B * (Fintype.card (ι k):ℝ))
    (hlin : ∀ k, s k ≤ C*((m k:ℝ)+1))
    (hNear : ∀ k i u, |u| ≤ 1 →
      ‖centeredPhaseMean (ν k i) (u/L k) (c k i)‖ ≤ 1 - a*u^2)
    (hFar : ∀ k i u, i ≠ anchor k → 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (ν k i) (u/L k) (c k i)‖ ≤ q)
    (hRetain : ∀ k u, 1 ≤ |u| → |u| ≤ Real.pi*L k →
      ‖centeredPhaseMean (ν k (anchor k)) (u/L k) (c k (anchor k))‖ ≤ ‖g u‖)
    (hmean : ∀ k, ∑ i,c k i = (n k:ℝ))
    (h1 : ∀ k i, Integrable (fun j : ℕ => normalizedDeviation (c k i) (L k) j) (ν k i))
    (h2 : ∀ k i, Integrable (fun j : ℕ => (normalizedDeviation (c k i) (L k) j)^2) (ν k i))
    (h3 : ∀ k i, Integrable (fun j : ℕ => |normalizedDeviation (c k i) (L k) j|^3) (ν k i))
    (hCenter : ∀ k i, (∫ j : ℕ, normalizedDeviation (c k i) (L k) j ∂ν k i) = 0)
    (hVar : ∀ k, (∑ i, ∫ j : ℕ, (normalizedDeviation (c k i) (L k) j)^2 ∂ν k i) = (s k)^2)
    (hThird : ∀ k, (∑ i, ∫ j : ℕ, |normalizedDeviation (c k i) (L k) j|^3 ∂ν k i) ≤ M*(s k)^2)
    (hVarSq : ∀ k, (∑ i, (∫ j : ℕ, (normalizedDeviation (c k i) (L k) j)^2 ∂ν k i)^2) ≤ M*(s k)^2) :
    Tendsto (fun k => (s k * L k) * reservoirProductMass (ν k) (n k)) atTop
      (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi))) := by
  refine reservoir_scaled_mass_from_split_gap_count ν c n s L m hm anchor g hg ha hB hq hq1 hs hL hπ
    hdiv hcard hsize hlin hNear hFar hRetain hmean (integrableOn_standardizedKernel ν c _) ?_
  intro z
  let X (k : ℕ) (i : ι k) (j : ℕ) := normalizedDeviation (c k i) (L k) j
  have H := reservoir_array_centered_tendsto ν X s hM hs hdiv h1 h2 h3 hCenter hVar hThird hVarSq z
  refine H.congr' (Eventually.of_forall fun k => ?_)
  unfold standardizedKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold centeredPhaseMean
  apply integral_congr_ae
  apply Eventually.of_forall
  intro j
  apply congrArg Complex.exp
  dsimp [X,normalizedDeviation]
  push_cast
  ring


#print axioms reservoir_scaled_mass_of_centered_moments_count
end KiwiLean.R404
