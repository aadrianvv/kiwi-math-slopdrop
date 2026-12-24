import KiwiLean.R404.TriangularFixedCircuitInterior
import KiwiLean.R404.TriangularFixedCircuitScaledWidth

/-! Exact §7(15) envelope above a fixed positive scaled frequency.
The sufficient percolation inputs are the ordinary site/circuit/strip
tests themselves, never a Fourier bound or an exterior-record law. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical Real ProbabilityTheory

namespace KiwiLean.R404.Triangular

structure FixedCircuitOrdinary {l : ℕ} (C : AnnularCandidate 0 l)
    (p : Set.Icc (0:ℝ) 1) (K k c c₁ c₂ c₃ : ℝ) : Prop where
  arm_upper : ∀ L : ℕ, 0 < L → L ≤ l →
    (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)
  arm_lower : ∀ L : ℕ, 0 < L → L ≤ l →
    k*(L:ℝ)^(-armExponent) ≤ (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω}
  shield : ∀ t : ℕ, 20 ≤ t → 1200*t ≤ l → ∀ z,
    c ≤ (siteLaw p).real (closedCircuitRSWEvent z t)
  strip : ∀ t : ℕ, 20 ≤ t → ∀ (ht : 0 < t) (h : 1200*t ≤ l)
    (j : Fin (reservoirStripCount l t)),
      let d := C.chosenReservoirStrip ht h j
      let S := stripTrialDomain t (reservoirStripCenter j) d.peak
      c₁ ≤ (colorsOnLaw S p).real (smallCircuitTrial S d.center t) ∧
      c₂ ≤ (colorsOnLaw S p).real (largeCircuitTrial S d.peak t) ∧
      c₃ ≤ (colorsOnLaw S p).real (bridgeWalkTrial S d.peak d.center t)

theorem exists_fixedInterior_scaled_envelope {K k c ε c₁ c₂ c₃ u₀ : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hc : 0 < c) (hε : 0 < ε)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) (hu₀ : 0 < u₀) :
    ∃ B > 0, ∀ {l : ℕ}, 24000 ≤ l → ∀ (C : AnnularCandidate 0 l)
      {seed : Site}, seed ∈ C.boundary → ∀ (p : Set.Icc (0:ℝ) 1),
      ε ≤ (p:ℝ) → ε ≤ 1 - (p:ℝ) →
      FixedCircuitOrdinary C p K k c c₁ c₂ c₃ →
      (∀ (t : ℕ) (ht : 0 < t) (h : 1200*t ≤ l) (j : Fin (reservoirStripCount l t)),
        AnnularCandidate.ExteriorEnvelope (C.forcedStripCenter ht h j) t) →
      ∀ u : ℝ, u₀ ≤ |u| → |u| ≤ π*(l:ℝ)^volumeExponent →
      ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
        Real.exp (-B * |u|^(1/volumeExponent)) := by
  obtain ⟨a,ha,haπ,haHi,haLo⟩ := exists_fisher_alpha hK hk
  let α := min a (u₀^(1/volumeExponent)/1200)
  have hu : 0 < u₀^(1/volumeExponent) := Real.rpow_pos_of_pos hu₀ _
  have hα : 0 < α := lt_min ha (by positivity)
  have hαsmall : 1200*α ≤ u₀^(1/volumeExponent) := by
    have H := min_le_right a (u₀^(1/volumeExponent)/1200)
    dsimp only [α]
    linarith only [H]
  have hαpow : α^volumeExponent ≤ a^volumeExponent :=
    Real.rpow_le_rpow hα.le (min_le_left _ _) volumeExponent_pos.le
  have hαHi : fisherModerateUpper K k * α^volumeExponent ≤ π :=
    (mul_le_mul_of_nonneg_left hαpow (fisherModerateUpper_pos hK hk).le).trans haHi
  have hαLo : fisherModerateLower k * (α/2)^volumeExponent ≤ π := by
    refine le_trans ?_ haLo
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        volumeExponent_pos.le) (fisherModerateLower_pos hk).le
  obtain ⟨κ,hκ,Hκ⟩ := exists_fixedCircuit_width_bound hK hk hc hε hα
    (t₀ := 20) le_rfl (hαpow.trans haπ) hαHi hαLo
  let Q := (1-Real.exp (-κ))*(c₁*c₂*c₃)
  have hQ : 0 < Q := by
    have h₀ : Real.exp (-κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact mul_pos (sub_pos.mpr h₀) (mul_pos (mul_pos h₁ h₂) h₃)
  let A := 1200*fisherWidthCeiling α 20
  have hA : 0 < A := mul_pos (by norm_num) (fisherWidthCeiling_pos hα 20)
  refine ⟨Q/A,div_pos hQ hA,?_⟩
  intro l hl C seed hs p hp hp' H hEnv u hmin hmax
  let θ := u/(l:ℝ)^volumeExponent
  let t := fisherWidth α 20 θ
  have hl' : 0 < l := by omega
  have hθ : θ ≠ 0 := by
    have hu' : u ≠ 0 := by intro he; simp [he] at hmin; linarith
    exact div_ne_zero hu' (Real.rpow_pos_of_pos (by exact_mod_cast hl') _).ne'
  have hθπ : |θ| ≤ π := by
    change |u/(l:ℝ)^volumeExponent| ≤ _
    have hlR : 0 < (l:ℝ) := by exact_mod_cast hl'
    have hP := Real.rpow_pos_of_pos hlR volumeExponent
    rw [abs_div,abs_of_pos hP,div_le_iff₀ hP]
    exact hmax
  obtain ⟨ht,h,hscl⟩ := fixedCircuit_width_fits_and_scale hu₀ hα (by norm_num : 0 < (20:ℕ))
    hl' (show 1200*20 ≤ l from hl) hαsmall hmin hmax
  have ht20 : 20 ≤ t := fisherWidth_ge_base hθ hα (by norm_num)
  have htl : 3*t ≤ l := (Nat.mul_le_mul_right t (by decide : 3 ≤ 1200)).trans h
  rw [C.fixedInterior_characteristic_norm_eq ht h (hEnv t ht h) hs p θ]
  refine (Hκ hθ hθπ C ht h (hEnv t ht h) hs p hp hp'
    (H.shield t ht20 h) (fun L hL hLt => H.arm_upper L hL (hLt.trans htl))
    (H.arm_lower (3*t) (Nat.mul_pos (by decide) ht) htl) h₁.le h₂.le h₃.le
    (H.strip t ht20 ht h)).trans ?_
  rw [Real.exp_le_exp]
  have H' := mul_le_mul_of_nonpos_left hscl (neg_nonpos.mpr hQ.le)
  convert H' using 1 <;> dsimp only [Q,A] <;> ring

#print axioms exists_fixedInterior_scaled_envelope
end KiwiLean.R404.Triangular
