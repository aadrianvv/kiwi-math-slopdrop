import KiwiLean.P4b.SpeedComparison
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Local Lipschitz continuity follows from the same weighted
perturbation, with no speed-up. -/
namespace KiwiLean.P4b
open Real Set Filter
open scoped Topology
noncomputable section

variable {θ : ℝ → ℝ} {a b d l κ c C M t L η δ : ℝ}

theorem relative_band (hθ : Principle θ) (hp : PositiveRates θ) (hl : 0 < l) :
    ∃ K : ℝ, 0 < K ∧ ∀ a ∈ band l, ∀ b ∈ band l,
      (1-K* |a-b|)*θ b ≤ θ a := by
  obtain ⟨κ,c,hκ₀,hκ,hc,hrep⟩ := slow_defect hl
  obtain ⟨C,hC,htr⟩ := hθ l κ hl hκ₀
  obtain ⟨M,hM,hs⟩ := uniform_shapes hl
  let D := M*(1+2/l)/c
  have hd : 0 < D := by unfold D; positivity
  refine ⟨(2+C)*D,by positivity,?_⟩
  intro a ha b hb
  by_cases hab : a = b
  · simp [hab]
  let ε := D* |a-b|
  have he : 0 < ε := mul_pos hd (abs_pos.mpr (sub_ne_zero.mpr hab))
  have hpa := hp a ⟨band_pos hl ha, band_upper hl ha⟩
  have hpb := hp b ⟨band_pos hl hb, band_upper hl hb⟩
  rw [mul_assoc (2+C) D]
  change (1-(2+C)*ε)*θ b ≤ θ a
  by_cases h : 1 ≤ (2+C)*ε
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpb.le).trans hpa.le
  have he' : ε < 1/2 := by linarith [mul_pos hC he]
  have hz : 0 ≤ 1-C*ε := by linarith
  refine le_trans ?_ (htr a ha b hb 1 (by norm_num) ε ⟨he,he'⟩ hz ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith) hpb.le
  intro r hr
  rw [one_mul]
  have h₀ := hurst_loss hl hs hb ha hr
  have h₁ := (weighted_absorb hl hr).trans
    (mul_le_mul_of_nonneg_left (weight_mono (show κ ≤ l/2 by linarith) hr) (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left (hrep b hb 1 (by norm_num) r hr) he.le
  rw [one_mul] at h₂
  have heq : ε*c = M* |a-b| *(1+2/l) := by
    unfold ε D
    field_simp
  have h₃ : R a r - R b r ≤ ε*c*lagWeight κ r := by
    rw [heq]
    linarith only [(le_abs_self _).trans h₀, mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ M* |a-b| by positivity)]
  linarith only [h₂,h₃]

theorem lipschitz (hθ : Principle θ) (hp : PositiveRates θ) :
    LocallyLipschitzOn (Ioo (0:ℝ) 1) θ := by
  intro h hh
  let l := min h (1-h)/2
  have hl : 0 < l := half_pos (lt_min hh.1 (sub_pos.mpr hh.2))
  have h₁ : l < h := by unfold l; linarith [min_le_left h (1-h),hh.1]
  have h₂ : h < 1-l := by unfold l; linarith [min_le_right h (1-h),hh.2]
  obtain ⟨K,hK,hb⟩ := relative_band hθ hp hl
  let U := band l ∩ {a : ℝ | K * |h-a| < 1/2}
  have hu : U ∈ 𝓝 h := by
    have hc : Continuous (fun x : ℝ ↦ K * |h-x|) := by fun_prop
    exact inter_mem (Icc_mem_nhds h₁ h₂) (hc.continuousAt
      (gt_mem_nhds (show K * |h-h| < 1/2 by norm_num)))
  have he := hp h hh
  have hU (x : ℝ) (hx : x ∈ U) : θ x ≤ 2*θ h := by
    have h₀ := hp x ⟨band_pos hl hx.1,band_upper hl hx.1⟩
    have hs : K * |h-x| < 1/2 := hx.2
    linarith only [hb h ⟨h₁.le,h₂.le⟩ x hx.1, mul_lt_mul_of_pos_right hs h₀]
  refine ⟨⟨2*K*θ h,by positivity⟩, U, mem_nhdsWithin_of_mem_nhds hu, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul (K := ⟨2*K*θ h,by positivity⟩) (f := θ) (s := U) ?_
  intro a ha b hb'
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  change -(2*K*θ h* |a-b|) ≤ θ a - θ b ∧ θ a - θ b ≤ 2*K*θ h* |a-b|
  have hd : 0 ≤ K * |a-b| := by positivity
  have hba := hb b hb'.1 a ha.1
  rw [abs_sub_comm] at hba
  exact ⟨by linarith only [hb a ha.1 b hb'.1, mul_le_mul_of_nonneg_left (hU b hb') hd],
    by linarith only [hba, mul_le_mul_of_nonneg_left (hU a ha) hd]⟩

#print axioms relative_band
#print axioms lipschitz
end
end KiwiLean.P4b
