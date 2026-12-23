module

public import KiwiLean.S0512.Law
public import KiwiLean.S0512.Reflect
public import KiwiLean.S0512.Mixing
public import KiwiLean.S0512.Regimes

@[expose] public section

namespace KiwiLean.S0512

noncomputable section

structure FiniteAttainingLaw (d p g : ℝ) where
  Ω : Type
  [inst : Fintype Ω]
  mass : Ω → ℝ
  B : Ω → Bool
  X : Ω → ℝ
  Y : Ω → ℝ
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  mass_total : General.expectation mass (fun _ ↦ 1) = 1
  calibratedX : General.PointCalibrated mass B X
  calibratedY : General.PointCalibrated mass B Y
  prior_eq : General.prior mass B = p
  disagreement_eq : General.disagreement mass X Y d = g
  X_nonneg : ∀ ω, 0 ≤ X ω
  X_le_one : ∀ ω, X ω ≤ 1
  Y_nonneg : ∀ ω, 0 ≤ Y ω
  Y_le_one : ∀ ω, Y ω ≤ 1

def nonlinearFiniteLaw {d p : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hp : 0 ≤ p) (hpS : p ≤ flatS d) :
    FiniteAttainingLaw d p (nonlinearG d p) := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hl0, hlE⟩ := pairRoot_mem hd hd1 hp hpS
  obtain ⟨hM, _, _, _⟩ := dual_parameter_facts hd hd1 hl0 hlE
  have hh0 : 0 < high d (pairRoot d p) := by
    unfold high
    linarith
  have hh1 : high d (pairRoot d p) ≤ 1 := by
    unfold high
    unfold forecastE at hlE
    linarith
  have hden : pairRoot d p + high d (pairRoot d p) ≠ 0 := by
    unfold high
    linarith
  obtain ⟨_, _, _, _, _, hdis, _⟩ := finite_law_nonlinear hd hd1 hp hpS
  let l := pairRoot d p
  have hl1 : l ≤ 1 := by
    dsimp [l]
    unfold forecastE at hlE
    linarith
  exact
    { Ω := LawAtom
      mass := lawMass d l
      B := lawB
      X := lawX d l
      Y := lawY d l
      mass_nonneg := lawMass_nonneg hl0 hd0.le hh0 hh1
      mass_total := lawMass_total hh0.ne' hden
      calibratedX := lawCalibratedX hd0.ne' hh0.ne' hden
      calibratedY := lawCalibratedY hd0.ne' hh0.ne' hden
      prior_eq := by rw [lawPrior, pairPrior_pairRoot hd0 hp]
      disagreement_eq := by rw [lawDisagreement, hdis]
      X_nonneg := by
        intro ω
        rcases ω with ⟨a, b⟩
        cases a <;> simp [lawX, forecastX, forecastPair] <;> linarith
      X_le_one := by
        intro ω
        rcases ω with ⟨a, b⟩
        cases a <;> simp [lawX, forecastX, forecastPair] <;> linarith
      Y_nonneg := by
        intro ω
        rcases ω with ⟨a, b⟩
        cases a <;> simp [lawY, forecastY, forecastPair] <;> linarith
      Y_le_one := by
        intro ω
        rcases ω with ⟨a, b⟩
        cases a <;> simp [lawY, forecastY, forecastPair] <;> linarith }

def FiniteAttainingLaw.reflect {d p g : ℝ} (L : FiniteAttainingLaw d p g) :
    FiniteAttainingLaw d (1 - p) g := by
  letI := L.inst
  exact
    { Ω := L.Ω
      inst := L.inst
      mass := L.mass
      B := reflectB L.B
      X := reflectForecast L.X
      Y := reflectForecast L.Y
      mass_nonneg := L.mass_nonneg
      mass_total := L.mass_total
      calibratedX := pointCalibrated_reflectB L.calibratedX
      calibratedY := pointCalibrated_reflectB L.calibratedY
      prior_eq := by rw [prior_reflectB_eq_one_sub L.mass_total, L.prior_eq]
      disagreement_eq := by rw [disagreement_reflectForecast, L.disagreement_eq]
      X_nonneg := reflectForecast_nonneg L.X_le_one
      X_le_one := reflectForecast_le_one L.X_nonneg
      Y_nonneg := reflectForecast_nonneg L.Y_le_one
      Y_le_one := reflectForecast_le_one L.Y_nonneg }

def FiniteAttainingLaw.mix {d p₁ p₂ g₁ g₂ : ℝ}
    (L₁ : FiniteAttainingLaw d p₁ g₁) (L₂ : FiniteAttainingLaw d p₂ g₂)
    (μ : ℝ) (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    FiniteAttainingLaw d (μ * p₁ + (1 - μ) * p₂) (μ * g₁ + (1 - μ) * g₂) := by
  letI := L₁.inst
  letI := L₂.inst
  exact
    { Ω := L₁.Ω ⊕ L₂.Ω
      mass := mixMass μ L₁.mass L₂.mass
      B := mixB L₁.B L₂.B
      X := mixForecast L₁.X L₂.X
      Y := mixForecast L₁.Y L₂.Y
      mass_nonneg := mixMass_nonneg hμ₀ hμ₁ L₁.mass_nonneg L₂.mass_nonneg
      mass_total := mixMass_total_eq_one L₁.mass_total L₂.mass_total
      calibratedX := pointCalibrated_mixMass L₁.calibratedX L₂.calibratedX
      calibratedY := pointCalibrated_mixMass L₁.calibratedY L₂.calibratedY
      prior_eq := by rw [prior_mixMass, L₁.prior_eq, L₂.prior_eq]
      disagreement_eq := by rw [disagreement_mixMass, L₁.disagreement_eq, L₂.disagreement_eq]
      X_nonneg := by
        intro ω
        cases ω with
        | inl ω => exact L₁.X_nonneg ω
        | inr ω => exact L₂.X_nonneg ω
      X_le_one := by
        intro ω
        cases ω with
        | inl ω => exact L₁.X_le_one ω
        | inr ω => exact L₂.X_le_one ω
      Y_nonneg := by
        intro ω
        cases ω with
        | inl ω => exact L₁.Y_nonneg ω
        | inr ω => exact L₂.Y_nonneg ω
      Y_le_one := by
        intro ω
        cases ω with
        | inl ω => exact L₁.Y_le_one ω
        | inr ω => exact L₂.Y_le_one ω }

def mixWeight (a b p : ℝ) : ℝ := (p - b) / (a - b)

lemma mixWeight_mem {a b p : ℝ} (hne : a ≠ b)
    (hp : min a b ≤ p) (hp' : p ≤ max a b) :
    0 ≤ mixWeight a b p ∧ mixWeight a b p ≤ 1 := by
  rcases le_total a b with hab | hba
  · have hlt : a < b := lt_of_le_of_ne hab hne
    rw [min_eq_left hab] at hp
    rw [max_eq_right hab] at hp'
    have hden : a - b < 0 := by linarith
    unfold mixWeight
    constructor
    · exact div_nonneg_of_nonpos (by linarith) hden.le
    · rw [div_le_iff_of_neg hden]
      linarith
  · have hlt : b < a := lt_of_le_of_ne hba (Ne.symm hne)
    rw [min_eq_right hba] at hp
    rw [max_eq_left hba] at hp'
    have hden : 0 < a - b := by linarith
    unfold mixWeight
    constructor
    · exact div_nonneg (by linarith) hden.le
    · rw [div_le_iff₀ hden]
      linarith

lemma mixWeight_prior {a b p : ℝ} (hne : a ≠ b) :
    mixWeight a b p * a + (1 - mixWeight a b p) * b = p := by
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  unfold mixWeight
  field_simp [hab]
  ring

lemma flatS_nonneg {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) : 0 ≤ flatS d := by
  have he : 0 ≤ forecastE d := by
    unfold forecastE
    linarith
  unfold flatS
  exact div_nonneg (mul_nonneg (by norm_num) he) (by linarith)

lemma flatP_eq_one_sub_flatS {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    flatP d = 1 - flatS d := by
  have hden : 2 - d ≠ 0 := by linarith
  unfold flatP flatS forecastE
  field_simp [hden]
  ring

lemma high_forecastE (d : ℝ) : high d (forecastE d) = 1 := by
  unfold high forecastE
  ring

lemma nonlinearG_flatS {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    nonlinearG d (flatS d) = flatS d := by
  have he : 0 ≤ forecastE d := by
    unfold forecastE
    linarith
  have h := nonlinearG_pairPrior (d := d) (l := forecastE d) hd hd1 he le_rfl
  rw [pairPrior_at_e hd hd1, high_forecastE, div_one] at h
  exact h

def flatBaseFiniteLaw {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    FiniteAttainingLaw d (flatS d) (flatS d) := by
  have h := nonlinearFiniteLaw hd hd1 (flatS_nonneg hd hd1) (le_refl (flatS d))
  rw [nonlinearG_flatS hd hd1] at h
  exact h

def flatFiniteLaw {d p : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hp : min (flatS d) (flatP d) ≤ p) (hp' : p ≤ max (flatS d) (flatP d)) :
    FiniteAttainingLaw d p (flatS d) := by
  let base := flatBaseFiniteLaw hd hd1
  by_cases h : flatS d = flatP d
  · have hpP : p = flatP d := by
      rw [h] at hp hp'
      simp only [min_self, max_self] at hp hp'
      exact le_antisymm hp' hp
    have hps : p = flatS d := hpP.trans h.symm
    rw [hps]
    exact base
  · let μ := mixWeight (flatS d) (flatP d) p
    have hμ := mixWeight_mem h hp hp'
    have hm := base.mix base.reflect μ hμ.1 hμ.2
    have hprior : μ * flatS d + (1 - μ) * (1 - flatS d) = p := by
      rw [← flatP_eq_one_sub_flatS hd hd1]
      simpa [μ] using
        (mixWeight_prior (a := flatS d) (b := flatP d) (p := p) h)
    have hdis : μ * flatS d + (1 - μ) * flatS d = flatS d := by ring
    rw [hprior, hdis] at hm
    exact hm

end

end KiwiLean.S0512
