import KiwiLean.P4a.MovingPrefactor
import KiwiLean.P4a.MovingOriginal
import KiwiLean.P4a.LevelExpansion

/-! The exact level-one asymptotic and a possibly signed leading term
for the tested product give a positive coefficient and relative power
saving for the physical probability. -/
namespace KiwiLean.P4a.Moving
open Set ProbabilityTheory MeasureTheory Filter Real Asymptotics KiwiLean.P4b
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H C ε L δ K : ℝ} {X : ℝ → Ω → ℝ}

theorem level_lower (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hf : PowerSaving (survivalProb F) H) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in atTop,
      c ≤ exp ((1-H)*s)*P.real {ω | ∀ t ∈ Icc 0 s, X t ω ≤ exp (-H*t)} := by
  obtain ⟨B,d,hB,hd,h⟩ := hf
  obtain ⟨M,_,hm⟩ := isBigO_iff'.mp h
  have ht := ((tendsto_rpow_neg_atTop hd).comp tendsto_exp_atTop).const_mul M
  rw [mul_zero] at ht
  refine ⟨B/2,by positivity,?_⟩
  filter_upwards [tendsto_exp_atTop.eventually hm,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with s hms hts
  have hq : survivalProb F (exp s) ≤ P.real {ω | ∀ t ∈ Icc 0 s, X t ω ≤ exp (-H*t)} := by
    refine le_trans (b := continuousProb F (fun _ ↦ 1) (exp s)) ?_ ?_
    · exact measureReal_mono (fun _ h t ht ↦ h t ⟨zero_le_one.trans ht.1,ht.2⟩)
    rw [continuous_law F hJ h₀ h₁ hX hcont _ (exp_pos s),Real.log_exp]
    simp only [actual,barrier,mul_one,le_refl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (exp_pos _).le)
  simp only [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (exp_pos s) (-d))] at hms
  have hh : 1/2 ≤ survivalProb F (exp s) / (B * exp s ^ (-(1-H))) := by
    change M * exp s ^ (-d) < 1/2 at hts
    linarith only [(abs_le.mp hms).1,hts]
  rw [← Real.exp_mul,show s * -(1-H) = -((1-H)*s) by ring,Real.exp_neg,
    ← div_eq_mul_inv,div_div_eq_mul_div] at hh
  exact (by linarith only [(le_div_iff₀ hB).mp hh])

theorem power_saving (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hf : PowerSaving (survivalProb F) H)
    (hC : 0 ≤ C) (hε : 0 < ε) (S : ℝ → Set ℝ) (b : ℝ → ℝ)
    (hS : ∀ᶠ s in atTop, S s ⊆ Icc 0 s)
    (hb : ∀ᶠ s in atTop, ∀ t ∈ S s, |b t| ≤ C*exp (-ε*t))
    (p : ℝ → ℝ) (hp : ∀ᶠ s in atTop, p (exp s) = P.real (actual X (S s) b))
    (hδ : 0 < δ) (hK : 0 ≤ K)
    (he : ∀ᶠ s in atTop,
      |exp ((1-H)*s)*P.real (actual X (S s) b) - L| ≤ K*exp (-δ*s)) : PowerSaving p H := by
  obtain ⟨c,hc,hq⟩ := level_lower F hJ h₀ h₁ hX hcont hf
  have hK' : 0 < K + 1 := by linarith
  have he' : ∀ᶠ s in atTop,
      |exp ((1-H)*s)*P.real (actual X (S s) b) - L| ≤ (K+1)*exp (-δ*s) :=
    he.mono fun _ hs ↦ hs.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le)
  have hl := moving_observation_pos hJ h₀ h₁ hC hε hX hcont (sub_nonneg.mpr h₁.le)
    hc hq S b hS hb hδ hK' he'
  have hex : Expansion p (1-H) L δ := by
    refine Expansion.of_log hK' ?_
    filter_upwards [hp,he'] with s hps hes
    rwa [hps]
  exact ⟨L,δ,hl,hδ,hex.relative hl⟩

#print axioms level_lower
#print axioms power_saving
end
end KiwiLean.P4a.Moving
