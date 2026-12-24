import KiwiLean.R404.Dec24ShapePositiveMoments
import KiwiLean.R404.Dec24ShapeMomentTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! K1613, §5. Weak convergence of nonnegative random variables plus
uniform exponential tails implies convergence of every positive real
moment. No boundedness of the original moment observable is assumed. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology

theorem all_positive_moments_of_weak_exp {P : ℕ→ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (weak : Tendsto P atTop (𝓝 ν)) {C c : ℝ} (hC : 0≤C) (hc : 0<c)
    (nonneg : ∀ n, ∀ᵐ x ∂(P n:Measure ℝ), 0≤x) (nonnegν : ∀ᵐ x ∂(ν:Measure ℝ), 0≤x)
    (tail : ∀ n k : ℕ, (P n:Measure ℝ) {x | (k:ℝ)≤x}≤ENNReal.ofReal (C*Real.exp (-c*k)))
    (tailν : ∀ k : ℕ, (ν:Measure ℝ) {x | (k:ℝ)≤x}≤ENNReal.ofReal (C*Real.exp (-c*k)))
    {p : ℝ} (hp : 0<p) :
    Tendsto (fun n => ∫ x, x^p ∂(P n:Measure ℝ)) atTop (𝓝 (∫ x, x^p ∂(ν:Measure ℝ))) := by
  let g (x : ℝ) := (max x 0)^p
  have gcont : Continuous g := (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr hp.le)
  have gnonneg (x : ℝ) : 0≤g x := Real.rpow_nonneg (le_max_right _ _) _
  obtain ⟨B,hB,H⟩ := dominated_positive_moment (E := ℝ) (p := p*2) (a := 1) (show 0<p*2 by positivity)
    (by norm_num) hc
  let M := B*(C*Real.exp (c/2)/(1-Real.exp (-c/2)))
  have Mnonneg : 0≤M := by
    dsimp [M]
    apply mul_nonneg hB.le
    apply div_nonneg (by positivity)
    linarith [Real.exp_lt_one_iff.mpr (show -c/2<0 by linarith)]
  have one (μ : Measure ℝ) (hn : ∀ᵐ x ∂μ, 0≤x)
      (ht : ∀ k : ℕ, μ {x | (k:ℝ)≤x}≤ENNReal.ofReal (C*Real.exp (-c*k))) :
      Integrable (fun x => (g x)^2) μ ∧ (∫ x, (g x)^2 ∂μ)≤M := by
    have hb := H μ measurable_id measurable_id (hn.mono fun x hx => ⟨hx,hx,by simp⟩) C hC ht
    have he : (fun x => (g x)^2) =ᵐ[μ] (fun x : ℝ => x^(p*2)) := by
      filter_upwards [hn] with x hx
      change ((max x 0)^p)^2=x^(p*2)
      rw [max_eq_left hx,Real.rpow_mul hx,Real.rpow_two]
    exact ⟨hb.1.congr he.symm, by rw [integral_congr_ae he]; exact hb.2⟩
  have T := weak_moment_transfer weak g gcont gnonneg Mnonneg
    (fun n => one (P n:Measure ℝ) (nonneg n) (tail n)) (one (ν:Measure ℝ) nonnegν tailν)
  have equ (μ : Measure ℝ) (h : ∀ᵐ x ∂μ, 0≤x) : (∫ x, g x ∂μ)=(∫ x, x^p ∂μ) := by
    apply integral_congr_ae
    exact h.mono fun x hx => by dsimp [g]; rw [max_eq_left hx]
  convert T using 1
  · funext n; exact (equ (P n:Measure ℝ) (nonneg n)).symm
  · exact congrArg nhds (equ (ν:Measure ℝ) nonnegν).symm

#print axioms all_positive_moments_of_weak_exp
end KiwiLean.R404.Shape
end
