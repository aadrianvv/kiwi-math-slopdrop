import KiwiLean.P4e.WindowLaw

/-! The expected range is twice the positive expected maximum. -/
namespace KiwiLean.P4e
open Set ProbabilityTheory MeasureTheory KiwiLean.P4b
open scoped unitInterval
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Trajectory}

theorem integrable_peak (h : HasGaussianLaw X P) :
    Integrable (fun ω ↦ peak (X ω)) P :=
  h.integrable.norm.mono'
    (continuous_peak.measurable.comp_aemeasurable h.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ abs_peak_le (X ω))

theorem integrable_width (h : HasGaussianLaw X P) :
    Integrable (fun ω ↦ width (X ω)) P :=
  (integrable_peak h).add (integrable_peak h.fun_neg)

theorem integrable_square (h : HasGaussianLaw X P) :
    Integrable (fun ω ↦ ‖X ω‖^2) P := by
  simp only [pow_two]
  exact h.memLp_two.norm.integrable_mul h.memLp_two.norm

theorem integral_eq_of_maps {Y : Ω → Trajectory} (hx : HasGaussianLaw X P)
    (hy : HasGaussianLaw Y P) (he : P.map X = P.map Y) (f : Trajectory → ℝ)
    (hc : Continuous f) : (∫ ω, f (X ω) ∂P) = ∫ ω, f (Y ω) ∂P := by
  rw [← integral_map hx.aemeasurable hc.aestronglyMeasurable,
    ← integral_map hy.aemeasurable hc.aestronglyMeasurable, he]

variable {H : ℝ} (F : FBM H)

theorem block_neg_law :
    F.μ.map (fun ω ↦ -F.block 1 ω) = F.μ.map (F.block 1) := by
  apply gaussian_paths_eq (F.block_law 1).fun_neg (F.block_law 1)
  · intro t
    simp [integral_neg, block_center]
  · intro s t
    simp

theorem start_zero (hH : 0 < H) : ∀ᵐ ω ∂F.μ, F.block 1 ω 0 = 0 := by
  have hn : 0 ≤ᵐ[F.μ] (fun ω ↦ F.block 1 ω 0 * F.block 1 ω 0) :=
    ae_of_all _ fun ω ↦ mul_self_nonneg _
  have he : (∫ ω, F.block 1 ω 0 * F.block 1 ω 0 ∂F.μ) = 0 := by
    rw [block_second,cov_same hH]
    exact Real.zero_rpow (by positivity)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn (block_pair_int F 0 0)).mp he] with ω h
  exact mul_self_eq_zero.mp h

def meanPeak := ∫ ω, peak (F.block 1 ω) ∂F.μ

theorem expected_width :
    (∫ ω, width (F.block 1 ω) ∂F.μ) = 2 * meanPeak F := by
  have he := integral_eq_of_maps (F.block_law 1).fun_neg (F.block_law 1)
    (block_neg_law F) peak continuous_peak
  unfold width meanPeak
  rw [integral_add (integrable_peak (F.block_law 1)) (integrable_peak (F.block_law 1).fun_neg)]
  linarith

theorem meanPeak_pos (hH : 0 < H) : 0 < meanPeak F := by
  have hn : 0 ≤ᵐ[F.μ] (fun ω ↦ peak (F.block 1 ω)) := by
    filter_upwards [start_zero F hH] with ω h using h.ge.trans (le_peak (F.block 1 ω) 0)
  have hi := integrable_peak (F.block_law 1)
  have hc : 0 ≤ meanPeak F := integral_nonneg_of_ae hn
  by_contra! h
  have h₁ := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (le_antisymm h hc)
  let Y := fun ω ↦ peak (F.block 1 ω) - F.block 1 ω 1
  have hy : 0 ≤ᵐ[F.μ] Y := ae_of_all _ fun ω ↦ sub_nonneg.mpr (le_peak _ 1)
  have hI : Integrable (fun ω ↦ F.block 1 ω 1) F.μ :=
    ((F.block_law 1).map_fun (ContinuousMap.evalCLM ℝ 1)).integrable
  have hz : (∫ ω, Y ω ∂F.μ) = 0 := by
    unfold Y
    rw [integral_sub hi hI, block_center, sub_zero]
    exact le_antisymm h hc
  have h₂ := (integral_eq_zero_iff_of_nonneg_ae hy (hi.sub hI)).mp hz
  have hz' : (∫ ω, F.block 1 ω 1 * F.block 1 ω 1 ∂F.μ) = 0 := by
    refine (integral_congr_ae (g := fun _ ↦ (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [h₁,h₂] with ω h₁ h₂
    change peak (F.block 1 ω) = 0 at h₁
    change peak (F.block 1 ω) - F.block 1 ω 1 = 0 at h₂
    have ha : F.block 1 ω 1 = 0 := by linarith
    simp [ha]
  rw [block_second,cov_same hH] at hz'
  exact (Real.rpow_pos_of_pos one_pos (2*H)).ne' hz'

#print axioms start_zero
#print axioms expected_width
#print axioms meanPeak_pos
end
end KiwiLean.P4e
