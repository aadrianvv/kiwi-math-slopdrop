import KiwiLean.P4a.MovingActualProduct
import KiwiLean.P4a.MovingKilledExpansion

/-! The quantitative log-time law for the actual same-space process. -/
namespace KiwiLean.P4a.Moving

open Set MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {X : ℝ → Ω → ℝ} {Z : ℝ → Ω → S} {g : S → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H ε C : ℝ} {K : ℝ → S × S → ℝ}

theorem actual_log_expansion (hm : MarkovState Z P)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hs : StationaryState Z P) (hz : ∀ t, Measurable (Z t))
    (hl : ∀ t, HasLaw (Z t) μ P) (hg : Measurable g)
    (he : ∀ t, X t =ᵐ[P] g ∘ Z t)
    (hfree : SuperDensity (μ.prod μ) (P.map (pair Z 0 1)))
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hK : KilledKernel Z g P (μ.restrict (negative g)) K)
    (hFlow : Perron.Flow (fun t ↦ kernelOp (μ.restrict (negative g)) (K t)))
    (hPriced : Perron.Priced (fun t ↦ kernelOp (μ.restrict (negative g)) (K t)) H)
    (A : Set ℝ) (B : ℝ → ℝ)
    (hObs : ∀ (m s : ℝ), 0 ≤ m → 0 ≤ s → s ≤ 1 → observed m s (A ∩ Icc m (m+s)))
    (hBound : ∀ (m s : ℝ), 0 ≤ m → 0 ≤ s → s ≤ 1 →
      ∀ t ∈ A ∩ Icc m (m+s), |B t| ≤ C * exp (-ε*m)) :
    ∃ B₀ δ L : ℝ, 0 ≤ B₀ ∧ 0 < δ ∧
      ∀ᶠ t in atTop, |exp ((1-H)*t)*P.real (actual X (A ∩ Icc 0 t) B)-L| ≤
        B₀*exp (-δ*t) := by
  let p (t : ℝ) := P.real (actual X (A ∩ Icc 0 t) B)
  let U (n : ℕ) := actual X (A ∩ Icc n ((n:ℝ)+1)) B
  let V (n : ℕ) (s : ℝ) := actual X (A ∩ Icc n ((n:ℝ)+s)) B
  have hAdm (n : ℕ) (s : ℝ) (h₀s : 0 ≤ s) (h₁s : s ≤ 1) :
      admissible X P ε C n s (V n s) :=
    ⟨_,B,hObs n s (Nat.cast_nonneg n) h₀s h₁s,
      hBound n s (Nat.cast_nonneg n) h₀s h₁s,EventuallyEq.rfl⟩
  exact log_of_killed hJ h₀ h₁ hX hc hs hz hl hg he hfree hε hC hK hFlow hPriced p U V
    (fun n ↦ hAdm n 1 zero_le_one le_rfl) (fun n s h₀s h₁s ↦ hAdm n s h₀s h₁s.le)
    (fun n s _ h₀s _ ↦ actual_product hm hs hz hl hg (Eventually.of_forall hc) he hfree A B n h₀s)

#print axioms actual_log_expansion
end
end KiwiLean.P4a.Moving
