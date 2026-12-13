import KiwiLean.P4a.MovingModel
import KiwiLean.P4a.MovingScheme
import KiwiLean.P4a.MovingLog
import KiwiLean.P4a.MovingSave
import KiwiLean.P4a.PerronKilled

/-! Discharge the logarithmic observation bound in the canonical model,
then transfer to the given fBM.  No regularity of either barrier is used. -/
namespace KiwiLean.P4a.Moving
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b
noncomputable section

variable {H C ε : ℝ}

theorem scheme_power_saving (F : FBM H) (h₀ : 0 < H) (h₁ : H < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) (A : Set ℝ) (B p : ℝ → ℝ)
    (ho : ∀ m s : ℝ, observed m s (A ∩ Icc m (m+s)))
    (hb : ∀ m s : ℝ, 0 ≤ m → ∀ t ∈ A ∩ Icc m (m+s), |B t| ≤ C * exp (-ε*m))
    (hp : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {X : ℝ → Ω → ℝ},
      (∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P) →
      (∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t) →
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) →
      ∀ T : ℝ, 0 < T → p T = P.real (actual X (A ∩ Icc 0 (log T)) B)) :
    PowerSaving p H := by
  apply with_model h₀ h₁
  intro Ω S mΩ mS P hP μ hμ _ _ J Z g X hJ hm hs hz hl hg he hX _ hc hi hd hfree
  obtain ⟨K,hK,hFlow,hPriced⟩ := hm.priced_flow hs hz hl hg F hJ h₀ h₁ he hi hd
  have hx (t : ℝ) : X t =ᵐ[P] g ∘ Z t := (hX t).symm.trans (he t)
  obtain ⟨D,δ,L,hD,hδ,h⟩ := actual_log_expansion hm hJ h₀ h₁ hX hc hs hz hl hg hx
    hfree hε hC hK hFlow hPriced A B (fun m s _ _ _ ↦ ho m s) (fun m s hm _ _ ↦ hb m s hm)
  refine power_saving F hJ h₀ h₁ hX (Eventually.of_forall hc) (fbm_power_saving F h₀ h₁)
    hC hε (fun s ↦ A ∩ Icc 0 s) B (Eventually.of_forall fun _ ↦ inter_subset_right)
    (Eventually.of_forall fun _ t ht ↦ hb t 0 ht.2.1 t ⟨ht.1,le_rfl,by simp⟩)
    p (Eventually.of_forall fun s ↦ ?_) hδ hD h
  simpa only [Real.log_exp] using hp hJ hX (Eventually.of_forall hc) (exp s) (exp_pos s)

theorem continuous_power_saving (F : FBM H) (h₀ : 0 < H) (h₁ : H < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) (b : ℝ → ℝ)
    (hb : ∀ u : ℝ, 1 ≤ u → |b u| ≤ C * u^(H-ε)) :
    PowerSaving (continuousProb F b) H := by
  refine scheme_power_saving F h₀ h₁ hC hε univ (barrier H b) _ univ_observed
    (continuous_decay hε hC hb) ?_
  intro Ω mΩ P hP J X hJ hX hc T hT
  exact continuous_scheme F hJ h₀ h₁ hX hc b hT

theorem integer_power_saving (F : FBM H) (h₀ : 0 < H) (h₁ : H < 1)
    (hC : 0 ≤ C) (hε : 0 < ε) (b : ℕ → ℝ)
    (hb : ∀ n : ℕ, 0 < n → |b n| ≤ C * (n:ℝ)^(H-ε)) :
    PowerSaving (integerProb F b) H := by
  refine scheme_power_saving F h₀ h₁ hC hε logIntegers (barrier H (integerBoundary b)) _
    integer_observed (fun m s _ ↦ integer_decay hε hC hb m s) ?_
  intro Ω mΩ P hP J X hJ hX hc T hT
  exact integer_scheme F hJ h₀ h₁ hX hc b hT

#print axioms scheme_power_saving
#print axioms continuous_power_saving
#print axioms integer_power_saving
end
end KiwiLean.P4a.Moving
