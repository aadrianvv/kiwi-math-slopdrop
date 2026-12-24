import KiwiLean.R404.ReservoirRetainedTail
import KiwiLean.R404.ReservoirArrayLimit

/-! Section 9's exact-size inversion on integer reservoir counts, from
the concrete centered moment and frequency budgets. No limit of a
characteristic function or integrability of its product is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

theorem continuous_centeredPhaseMean (μ : Measure ℕ) [IsProbabilityMeasure μ] (c : ℝ) :
    Continuous (fun t => centeredPhaseMean μ t c) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  unfold ContinuousAt centeredPhaseMean
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun _ => (measurable_of_countable _).aestronglyMeasurable
  · exact ⟨1,Eventually.of_forall fun s => ae_of_all _ fun n => by
      simp [Complex.norm_exp,Complex.mul_re,Complex.sub_im]⟩
  · apply ae_of_all
    intro n
    exact (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).continuousAt

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (ν : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (ν k i)]

theorem integrableOn_standardizedKernel
    (c : ∀ k, ι k → ℝ) (s : ℕ → ℝ) (k : ℕ) :
    IntegrableOn (standardizedKernel ν c s k) (fullFrequency s k) := by
  have H : Continuous (standardizedKernel ν c s k) := by
    unfold standardizedKernel
    exact continuous_finsetProd _ fun i _ =>
      (continuous_centeredPhaseMean (ν k i) (c k i)).comp (continuous_id.div_const (s k))
  exact H.integrableOn_Icc.mono_set Ioc_subset_Icc_self

def normalizedDeviation (c L x : ℝ) : ℝ := (x-c)/L

theorem reservoir_scaled_mass_of_centered_moments
    (c : ∀ k, ι k → ℝ) (n : ℕ → ℕ) (s L : ℕ → ℝ)
    (anchor : ∀ k, ι k) (g : ℝ → ℝ) (hg : Integrable g)
    {a B C q M : ℝ} (ha : 0 < a) (hB : 0 < B) (hq : 0 ≤ q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hs : ∀ k, 0 < s k) (hL : ∀ k, 0 < L k) (hπ : ∀ k, 1 ≤ Real.pi * L k)
    (hdiv : Tendsto s atTop atTop)
    (hcard : ∀ k, Fintype.card (ι k) = k+1)
    (hsize : ∀ k, (s k)^2 ≤ B * (Fintype.card (ι k):ℝ))
    (hlin : ∀ k, s k ≤ C*((k:ℝ)+1))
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
  refine reservoir_scaled_mass_from_split_gap ν c n s L anchor g hg ha hB hq hq1 hs hL hπ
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

#print axioms continuous_centeredPhaseMean
#print axioms reservoir_scaled_mass_of_centered_moments

end KiwiLean.R404
