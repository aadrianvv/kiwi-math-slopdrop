import KiwiLean.P4b.ComparePerturb
import KiwiLean.P4b.LampertiLaw
import KiwiLean.P4b.GridEstimate
import KiwiLean.P4b.TransferPrinciple

/-! Equations (7)–(9) on finite grids and then continuous time.
No joint probability space across Hurst parameters is assumed. -/
namespace KiwiLean.P4b
open Real MeasureTheory ProbabilityTheory Set Gauss
noncomputable section

universe u

theorem LampertiLaw.scaled {h f : ℝ} (L : LampertiLaw h) (hf : 0 < f)
    {ι : Type} [Fintype ι] (t : ι → ℝ) :
    Centered (L.μ.map (fun ω i ↦ L.X (f*t i) ω)) (fun i j ↦ R h (f * |t i - t j|)) := by
  have H := centered_grid L.gaussian L.centered L.covariance (fun i ↦ f*t i)
  simpa only [← mul_sub, abs_mul, abs_of_pos hf] using H

theorem StationaryRates.principle {θ : ℝ → ℝ} (h : StationaryRates.{u} θ) :
    Principle θ := by
  intro l κ hl hk
  obtain ⟨C,hC,hE⟩ := covariance_cost hk
  obtain ⟨Z,_⟩ := h (1/2) (by norm_num)
  refine ⟨4*C, by positivity, ?_⟩
  intro a ha b hb u hu ε he hz hcomp
  have ha₁ := band_pos hl ha
  have hb₁ := band_pos hl hb
  have hb₂ := band_upper hl hb
  obtain ⟨X,hX⟩ := h a ⟨ha₁,band_upper hl ha⟩
  obtain ⟨Y,hY⟩ := h b ⟨hb₁,hb₂⟩
  have hu' : 0 < u := by linarith [hu.1]
  refine rate_of_grid (X := X.samples) (Y := Y.samples) hu' hz X.measurable X.paths
    Y.measurable Y.paths hX hY ?_
  intro s _
  let t : ↥s → ℝ := fun i ↦ i.val
  have H := centered_grid X.gaussian X.centered X.covariance t
  have G := Y.scaled hu' t
  have S := Z.scaled (show 0 < 2*κ by positivity) t
  have hm := compare_perturb H G S (fun i ↦ by rw [sub_self,abs_zero,R_zero ha₁])
    (fun i ↦ by rw [sub_self,abs_zero,mul_zero,R_zero hb₁])
    (fun i ↦ by rw [sub_self,abs_zero,mul_zero,R_zero (by norm_num : (0:ℝ) < 1/2)])
    (fun i j ↦ (R_pos hb₁ hb₂ (mul_nonneg hu'.le (abs_nonneg _))).le) hC
    (hE t b hb₁ hb₂ u hu) he.1 he.2 (fun i j ↦ hcomp _ (abs_nonneg _))
  rw [← orthant_law (gaussian_grid X.gaussian t).aemeasurable,
    ← orthant_law (gaussian_grid Y.gaussian (fun i ↦ u*t i)).aemeasurable] at hm
  exact hm

#print axioms StationaryRates.principle
end
end KiwiLean.P4b
