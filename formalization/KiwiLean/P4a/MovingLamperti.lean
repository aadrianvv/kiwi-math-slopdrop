import KiwiLean.P4a.MovingDecay
import KiwiLean.P4a.LampertiBand

/-! No independent regularity or anti-concentration assumption on the
stationary output. Closed windows, including endpoints, are used throughout. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped symmDiff
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H ε C : ℝ} {X : ℝ → Ω → ℝ}

theorem lamperti_decay
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m s : ℝ) (S : Set ℝ) (b : ℝ → ℝ) (A : Set Ω),
      0 ≤ m → 0 ≤ s → s ≤ 1 → observed m s S →
      (s = 1 ∨ ∀ ω ∈ A, X m ω < 0) →
      (∀ t ∈ S, |b t| ≤ C * exp (-ε*m)) →
      P.real (A ∩ (actual X S b ∆ level X m s 0)) ≤
        D * exp (-(min ε (H/4))*m) := by
  have hg := (Isonormal.eval_process hJ (lampertiLoad h₀ h₁)).congr hX
  have hc (t : ℝ) : ∫ ω, X t ω ∂P = 0 :=
    (integral_congr_ae (hX t).symm).trans (Isonormal.eval_mean hJ _)
  have hk (s t : ℝ) : cov[X s,X t;P] = corr H |s-t| := by
    rw [← corr_gram h₀ h₁,← Isonormal.eval_cov hJ]
    unfold covariance
    rw [integral_congr_ae (hX s),integral_congr_ae (hX t)]
    apply integral_congr_ae
    filter_upwards [hX s,hX t] with ω hs ht
    rw [hs,ht]
  exact discrepancy_decay h₀ h₁ hg hc hk hcont (lamperti_interval_band hJ h₀ h₁ hX hcont)
    hε hC

#print axioms lamperti_decay
end
end KiwiLean.P4a.Moving
