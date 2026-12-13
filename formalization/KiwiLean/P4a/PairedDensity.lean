import KiwiLean.P4a.FreeDensity
import KiwiLean.P4a.PairDensity
import KiwiLean.P4a.PairedNoise

/-! Marginal and free transition density for the actual pair of filtered
families, with slow rates H and 1-H and weights 1/2 and H. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Isonormal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] Lp ℝ 2 P} {H t : ℝ}

def leftModes (h₀ : 1/2 < H) (h₁ : H < 1) :=
  mixedState h₀ h₁ (show 0 < H by linarith) h₁.le (show (0:ℝ) < 1/2 by norm_num)

def rightModes (h₀ : 1/2 < H) (h₁ : H < 1) :=
  mixedState h₀ h₁ (sub_pos.mpr h₁) (sub_le_self 1 (by linarith)) (show 0 < H by linarith)

def pairedNoise := (noise (ℕ ⊕ Unit)).prod (noise (ℕ ⊕ Unit))

instance : IsProbabilityMeasure pairedNoise := by
  unfold pairedNoise
  infer_instance

def pairedState (J : Paired →ₗᵢ[ℝ] Lp ℝ 2 P) (h₀ : 1/2 < H) (h₁ : H < 1) (s : ℝ) (ω : Ω) :=
  (state (J.comp driveL) (leftModes h₀ h₁) s ω,
   state (J.comp driveR) (rightModes h₀ h₁) s ω)

theorem pairedState_meas (J : Paired →ₗᵢ[ℝ] Lp ℝ 2 P) (h₀ : 1/2 < H) (h₁ : H < 1)
    (s : ℝ) : Measurable (pairedState J h₀ h₁ s) :=
  (state_meas _ _ _).prodMk (state_meas _ _ _)

variable [IsProbabilityMeasure P]

theorem paired_marginal (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 1/2 < H) (h₁ : H < 1) (s : ℝ) : HasLaw (pairedState J h₀ h₁ s) pairedNoise P := by
  have hp : 0 < H := by linarith
  have hi := (states_indep hJ (leftModes h₀ h₁) (rightModes h₀ h₁)).comp
    (measurable_pi_apply s) (measurable_pi_apply s)
  exact hi.hasLaw_prod
    (mixed_marginal (branch_law hJ driveL) h₀ h₁ hp h₁.le (show (0:ℝ) < 1/2 by norm_num) s)
    (mixed_marginal (branch_law hJ driveR) h₀ h₁ (sub_pos.mpr h₁) (sub_le_self 1 hp.le) hp s)

theorem paired_density (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 1/2 < H) (h₁ : H < 1) (s : ℝ) (ht : 0 < t) :
    EquivalentL2 (pairedNoise.prod pairedNoise)
      (P.map (fun ω ↦ (pairedState J h₀ h₁ s ω,pairedState J h₀ h₁ (s+t) ω))) := by
  have hp : 0 < H := by linarith
  let L := state (J.comp driveL) (leftModes h₀ h₁)
  let R := state (J.comp driveR) (rightModes h₀ h₁)
  let X := fun ω ↦ (L s ω,L (s+t) ω)
  let Y := fun ω ↦ (R s ω,R (s+t) ω)
  have mx : Measurable X := (state_meas _ _ _).prodMk (state_meas _ _ _)
  have my : Measurable Y := (state_meas _ _ _).prodMk (state_meas _ _ _)
  have hi : IndepFun X Y P := (states_indep hJ (leftModes h₀ h₁) (rightModes h₀ h₁)).comp
    ((measurable_pi_apply s).prodMk (measurable_pi_apply (s+t)))
    ((measurable_pi_apply s).prodMk (measurable_pi_apply (s+t)))
  let ρ := noise (ℕ ⊕ Unit)
  have hl : EquivalentL2 (ρ.prod ρ) (P.map X) :=
    mixed_density (branch_law hJ driveL) h₀ h₁ hp h₁.le (show (0:ℝ) < 1/2 by norm_num) s ht
  have hr : EquivalentL2 (ρ.prod ρ) (P.map Y) :=
    mixed_density (branch_law hJ driveR) h₀ h₁ (sub_pos.mpr h₁) (sub_le_self 1 hp.le) hp s ht
  have h := hl.paired hr
  rw [← hi.map_prod_eq_prod_map_map mx.aemeasurable my.aemeasurable,
    Measure.map_map (pairShuffle _ _).measurable (mx.prodMk my)] at h
  exact h

#print axioms paired_marginal
#print axioms paired_density
end
end KiwiLean.P4a
