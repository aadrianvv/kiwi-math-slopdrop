import KiwiLean.P4a.Expansion
import KiwiLean.P4b.LevelOne
import KiwiLean.P4b.FBMProcess

/-! Exact scalar formulation of the original power saving and the
conversion from a normalized semigroup estimate in log time. -/
namespace KiwiLean.P4a
open Real MeasureTheory Filter Asymptotics KiwiLean.P4b
open scoped Topology
noncomputable section

/-- The probability in the statement, not a stationary surrogate. -/
def survivalProb {h : ℝ} (F : FBM h) (T : ℝ) : ℝ :=
  levelOne (fun ω t ↦ F.B t ω) F.μ T

/-- The relative error is O(T^{-δ}) for some δ>0, with positive
leading coefficient and exactly the exponent 1-h. -/
def PowerSaving (p : ℝ → ℝ) (h : ℝ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    (fun T ↦ p T / (C*T^(-(1-h))) - 1) =O[atTop] (fun T : ℝ ↦ T^(-δ))

def SpectralEstimate (q : ℝ → ℝ) : Prop :=
  ∃ θ C δ K : ℝ, 0 < C ∧ 0 < δ ∧ 0 < K ∧
    ∀ᶠ s in atTop, |exp (θ*s)*q s - C| ≤ K*exp (-δ*s)

variable {θ C δ h : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ → ℝ} {μ : Measure Ω}

theorem Expansion.hasLevelRate (he : Expansion (levelOne X μ) θ C δ)
    (hc : 0 < C) (hd : 0 < δ) :
    HasLevelRate X μ θ :=
  ⟨he.eventually_pos hc hd,he.log_rate hc hd⟩

theorem SpectralEstimate.expansion {p q : ℝ → ℝ} (hs : SpectralEstimate q)
    (hq : ∀ᶠ s : ℝ in atTop, p (exp s) = q s) :
    ∃ θ C δ : ℝ, 0 < C ∧ 0 < δ ∧ Expansion p θ C δ := by
  obtain ⟨a,b,d,K,hb,hd,hK,he⟩ := hs
  refine ⟨a,b,d,hb,hd,Expansion.of_log hK ?_⟩
  filter_upwards [hq,he] with s hg hu
  rwa [hg]

theorem power_saving_of_estimate (F : FBM h)
    (hid : ∀ θ : ℝ, HasLevelRate (fun ω t ↦ F.B t ω) F.μ θ → θ = 1-h)
    {q : ℝ → ℝ} (hq : ∀ᶠ s : ℝ in atTop, survivalProb F (exp s) = q s)
    (hs : SpectralEstimate q) : PowerSaving (survivalProb F) h := by
  obtain ⟨θ,C,δ,hc,hd,he⟩ := hs.expansion hq
  have ha := hid θ (Expansion.hasLevelRate he hc hd)
  rw [ha] at he
  exact ⟨C,δ,hc,hd,he.relative hc⟩

#print axioms Expansion.hasLevelRate
#print axioms SpectralEstimate.expansion
#print axioms power_saving_of_estimate
end
end KiwiLean.P4a
