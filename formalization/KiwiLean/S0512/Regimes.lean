module

public import KiwiLean.S0512.DualExpectation
public import KiwiLean.S0512.FiniteLaw
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace KiwiLean.S0512

open scoped BigOperators

noncomputable section

def feasiblePoly (d l : ℝ) : ℝ :=
  2 * l ^ 2 - 4 * forecastE d * l + d * (1 - 2 * forecastE d)

def flatS (d : ℝ) : ℝ := 2 * forecastE d / (1 + forecastE d)

def flatP (d : ℝ) : ℝ := d / (2 - d)

def nonlinearG (d p : ℝ) : ℝ :=
  1 + p / d - Real.sqrt (1 + p ^ 2 / d ^ 2)

lemma dual_bound_normalized {d l : ℝ} (hd : 0 < d) (hM : 0 < denom d l) :
    (2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l) ↔
      2 * (1 - dualC d l) * forecastE d * denom d l ≤ (d + 2 * l ^ 2) * d := by
  rw [div_le_iff₀ hd]
  rw [show dualA d l * d = (d + 2 * l ^ 2) * d / denom d l by
    unfold dualA
    ring]
  exact le_div_iff₀ hM

lemma dual_bound_iff_feasible {d l : ℝ} (hd : 0 < d) (hM : 0 < denom d l) :
    (2 * (1 - dualC d l) * forecastE d / d ≤ dualA d l) ↔
      0 ≤ feasiblePoly d l := by
  rw [dual_bound_normalized hd hM]
  have hid := one_sub_dualC_mul_denom d l hM.ne'
  have hid' := congrArg (fun x : ℝ ↦ forecastE d * x) hid
  unfold feasiblePoly forecastE at *
  ring_nf at hid' ⊢
  constructor <;> intro h <;> nlinarith [hid']

def pairRoot (d p : ℝ) : ℝ :=
  (p - d + Real.sqrt (p ^ 2 + d ^ 2)) / 2

lemma pairPrior_le_two_mul {d l : ℝ} (hd : 0 < d) (hl : 0 ≤ l) :
    pairPrior d l ≤ 2 * l := by
  have hden : 0 < l + high d l := by
    unfold high
    linarith
  unfold pairPrior
  rw [div_le_iff₀ hden]
  exact mul_le_mul_of_nonneg_left (by unfold high; linarith) (by positivity)

lemma sqrt_pairPrior {d l : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hl : 0 ≤ l) (_hlE : l ≤ forecastE d) :
    Real.sqrt ((pairPrior d l) ^ 2 + d ^ 2) = 2 * l + d - pairPrior d l := by
  have hd0 : 0 < d := by linarith
  have hp := pairPrior_le_two_mul hd0 hl
  have hnonneg : 0 ≤ 2 * l + d - pairPrior d l := by linarith
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) hnonneg).mpr
  have hden : l + high d l ≠ 0 := by
    unfold high
    linarith
  unfold pairPrior high
  field_simp [hden]
  ring

lemma pairRoot_pairPrior {d l : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hl : 0 ≤ l) (hlE : l ≤ forecastE d) :
    pairRoot d (pairPrior d l) = l := by
  rw [pairRoot, sqrt_pairPrior hd hd1 hl hlE]
  ring

lemma nonlinearG_pairPrior {d l : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hl : 0 ≤ l) (hlE : l ≤ forecastE d) :
    nonlinearG d (pairPrior d l) = pairPrior d l / high d l := by
  have hd0 : 0 < d := by linarith
  have hh0 : 0 < high d l := by
    unfold high
    linarith
  have hden : l + high d l ≠ 0 := by
    unfold high
    linarith
  have hsqrt := sqrt_pairPrior hd hd1 hl hlE
  have hdiv : Real.sqrt (1 + (pairPrior d l) ^ 2 / d ^ 2) =
      Real.sqrt ((pairPrior d l) ^ 2 + d ^ 2) / d := by
    rw [show 1 + (pairPrior d l) ^ 2 / d ^ 2 =
      ((pairPrior d l) ^ 2 + d ^ 2) / d ^ 2 by field_simp [hd0.ne']; ring]
    rw [Real.sqrt_div (by positivity) (d ^ 2), Real.sqrt_sq hd0.le]
  rw [nonlinearG, hdiv, hsqrt]
  unfold pairPrior high
  field_simp [hd0.ne', hden, hh0.ne']
  ring

lemma pairPrior_strictMono_on {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a < b) :
    pairPrior d a < pairPrior d b := by
  have hb : 0 < b := ha.trans_lt hab
  have hda : 0 < a + high d a := by
    unfold high
    linarith
  have hdb : 0 < b + high d b := by
    unfold high
    linarith
  have hfactor : 0 < 2 * a * b + d * (a + b) + d ^ 2 := by positivity
  have hprod := mul_pos (sub_pos.mpr hab) hfactor
  unfold pairPrior
  rw [div_lt_div_iff₀ hda hdb]
  unfold high
  nlinarith [hprod]

lemma pairPrior_mono_on {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b) :
    pairPrior d a ≤ pairPrior d b := by
  rcases eq_or_lt_of_le hab with rfl | h
  · exact le_rfl
  · exact (pairPrior_strictMono_on hd ha h).le

lemma pairPrior_zero (d : ℝ) : pairPrior d 0 = 0 := by
  simp [pairPrior]

lemma pairPrior_at_e {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) :
    pairPrior d (forecastE d) = flatS d := by
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  have hden : forecastE d + high d (forecastE d) ≠ 0 := by
    unfold high
    linarith
  unfold pairPrior flatS
  have hhigh : high d (forecastE d) = 1 := by
    unfold high forecastE
    ring
  rw [hhigh]
  field_simp [hden]
  ring

lemma pairPrior_pairRoot {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) :
    pairPrior d (pairRoot d p) = p := by
  let s : ℝ := Real.sqrt (p ^ 2 + d ^ 2)
  have hs : s ^ 2 = p ^ 2 + d ^ 2 := by
    dsimp [s]
    exact Real.sq_sqrt (by positivity)
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.mpr (by positivity)
  have hden : pairRoot d p + high d (pairRoot d p) = p + s := by
    unfold pairRoot high
    dsimp [s]
    ring
  unfold pairPrior
  rw [hden]
  unfold pairRoot high
  dsimp [s] at *
  field_simp [show p + Real.sqrt (p ^ 2 + d ^ 2) ≠ 0 by linarith]
  nlinarith [hs]

lemma pairRoot_mem {d p : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hp : 0 ≤ p) (hpS : p ≤ flatS d) :
    0 ≤ pairRoot d p ∧ pairRoot d p ≤ forecastE d := by
  have hd0 : 0 < d := by linarith
  have he : 0 ≤ forecastE d := by
    unfold forecastE
    linarith
  have hs : d ≤ Real.sqrt (p ^ 2 + d ^ 2) := by
    have h := Real.sqrt_le_sqrt (show d ^ 2 ≤ p ^ 2 + d ^ 2 by nlinarith [sq_nonneg p])
    rwa [Real.sqrt_sq hd0.le] at h
  have hl0 : 0 ≤ pairRoot d p := by
    unfold pairRoot
    linarith
  refine ⟨hl0, ?_⟩
  by_contra! hlt
  have hstrict := pairPrior_strictMono_on (d := d) (a := forecastE d) (b := pairRoot d p)
    hd0 he hlt
  rw [pairPrior_pairRoot hd0 hp, pairPrior_at_e hd hd1] at hstrict
  linarith

lemma finite_law_nonlinear {d p : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hp : 0 ≤ p) (hpS : p ≤ flatS d) :
    (∀ a b, 0 ≤ atomMass d (pairRoot d p) a b) ∧
      (∑ a, ∑ b, atomMass d (pairRoot d p) a b) = 1 ∧
      (∑ a, ∑ b, outcomeIndicator b * atomMass d (pairRoot d p) a b) = p ∧
      (∀ x, Calibrated d (pairRoot d p) (forecastX d (pairRoot d p)) x) ∧
      (∀ x, Calibrated d (pairRoot d p) (forecastY d (pairRoot d p)) x) ∧
      disagreementMass d (pairRoot d p) = nonlinearG d p ∧
      dualA d (pairRoot d p) * p + dualC d (pairRoot d p) * (1 - p) = nonlinearG d p := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hl0, hlE⟩ := pairRoot_mem hd hd1 hp hpS
  obtain ⟨hM, had, hc0, hc1⟩ := dual_parameter_facts hd hd1 hl0 hlE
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
  obtain ⟨hnonneg, htotal, hprior, hcalX, hcalY, hdis, hdual⟩ :=
    finite_law_spec (d := d) (l := pairRoot d p) hl0 hd0 hh0 hh1 hden hM.ne'
  have hpair : pairPrior d (pairRoot d p) = p := pairPrior_pairRoot hd0 hp
  have hg := nonlinearG_pairPrior hd hd1 hl0 hlE
  rw [hpair] at hg
  have hdis' : disagreementMass d (pairRoot d p) = nonlinearG d p := by
    rw [hdis, hpair, ← hg]
  refine ⟨hnonneg, htotal, ?_, hcalX, hcalY, hdis', ?_⟩
  · rwa [hprior]
  · rwa [hpair, hdis'] at hdual

def thresholdL (d : ℝ) : ℝ :=
  forecastE d - Real.sqrt ((3 * forecastE d - 1) / 2)

def thresholdP (d : ℝ) : ℝ := pairPrior d (thresholdL d)

lemma feasiblePoly_eq (d l : ℝ) :
    feasiblePoly d l = 2 * (l - forecastE d) ^ 2 + (1 - 3 * forecastE d) := by
  unfold feasiblePoly forecastE
  ring

lemma feasiblePoly_of_e_le_third {d l : ℝ} (he : forecastE d ≤ 1 / 3) :
    0 ≤ feasiblePoly d l := by
  rw [feasiblePoly_eq]
  nlinarith [sq_nonneg (l - forecastE d)]

lemma feasiblePoly_iff_le_threshold {d l : ℝ} (_he : 1 / 3 < forecastE d)
    (_hl : 0 ≤ l) (hlE : l ≤ forecastE d) :
    0 ≤ feasiblePoly d l ↔ l ≤ thresholdL d := by
  have hsqrt := Real.sqrt_le_left (x := (3 * forecastE d - 1) / 2)
    (y := forecastE d - l) (sub_nonneg.mpr hlE)
  have hf : 0 ≤ 2 * (l - forecastE d) ^ 2 + (1 - 3 * forecastE d) ↔
      Real.sqrt ((3 * forecastE d - 1) / 2) ≤ forecastE d - l := by
    rw [hsqrt]
    constructor <;> intro h <;> nlinarith
  rw [feasiblePoly_eq, hf]
  unfold thresholdL
  constructor <;> intro h <;> linarith

lemma thresholdL_mem {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    0 < thresholdL d ∧ thresholdL d < forecastE d := by
  have he : 0 < forecastE d := by
    unfold forecastE
    linarith
  have he2 : forecastE d < 1 / 2 := by
    unfold forecastE
    linarith
  have he3 : 1 / 3 < forecastE d := by
    unfold forecastE
    linarith
  have hA : 0 < (3 * forecastE d - 1) / 2 := by linarith
  have hAe : (3 * forecastE d - 1) / 2 < forecastE d ^ 2 := by
    have hfactor : 0 < (1 - 2 * forecastE d) * (1 - forecastE d) := by
      have h1 : 0 < 1 - 2 * forecastE d := by linarith
      have h2 : 0 < 1 - forecastE d := by linarith
      exact mul_pos h1 h2
    nlinarith [hfactor]
  have hs0 : 0 < Real.sqrt ((3 * forecastE d - 1) / 2) := Real.sqrt_pos.mpr hA
  have hsE : Real.sqrt ((3 * forecastE d - 1) / 2) < forecastE d :=
    (Real.sqrt_lt (by positivity) he.le).mpr hAe
  unfold thresholdL
  constructor <;> linarith

lemma pairRoot_strictMono_on {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a < b) :
    pairRoot d a < pairRoot d b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hsquare : a ^ 2 < b ^ 2 := (sq_lt_sq₀ ha hb).mpr hab
  have hs := Real.sqrt_lt_sqrt (show 0 ≤ a ^ 2 + d ^ 2 by positivity)
    (show a ^ 2 + d ^ 2 < b ^ 2 + d ^ 2 by linarith)
  unfold pairRoot
  linarith

lemma pairRoot_mono_on {d a b : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b) :
    pairRoot d a ≤ pairRoot d b := by
  rcases eq_or_lt_of_le hab with rfl | h
  · exact le_rfl
  · exact (pairRoot_strictMono_on hd ha h).le

lemma thresholdP_le_flatS {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    thresholdP d ≤ flatS d := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hl0, hlE⟩ := thresholdL_mem hd hd2
  unfold thresholdP
  rw [← pairPrior_at_e hd (by linarith : d < 1)]
  exact pairPrior_mono_on hd0 hl0.le hlE.le

lemma pairRoot_thresholdP {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    pairRoot d (thresholdP d) = thresholdL d := by
  obtain ⟨hl0, hlE⟩ := thresholdL_mem hd hd2
  unfold thresholdP
  exact pairRoot_pairPrior hd (by linarith) hl0.le hlE.le

lemma feasiblePairRoot_of_e_le_third {d p : ℝ} (he : forecastE d ≤ 1 / 3) :
    0 ≤ feasiblePoly d (pairRoot d p) :=
  feasiblePoly_of_e_le_third he

lemma feasiblePairRoot_of_le_thresholdP {d p : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hp : 0 ≤ p) (hpP : p ≤ thresholdP d) :
    0 ≤ feasiblePoly d (pairRoot d p) := by
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  have hpS : p ≤ flatS d := hpP.trans (thresholdP_le_flatS hd hd2)
  obtain ⟨hl0, hlE⟩ := pairRoot_mem hd hd1 hp hpS
  have hmono : pairRoot d p ≤ pairRoot d (thresholdP d) :=
    pairRoot_mono_on hd0 hp hpP
  rw [pairRoot_thresholdP hd hd2] at hmono
  apply (feasiblePoly_iff_le_threshold (d := d) (l := pairRoot d p)
    (by unfold forecastE; linarith) hl0 hlE).mpr
  exact hmono

lemma calibrated_nonlinear_upper_of_feasible {Ω : Type*} [Fintype Ω]
    {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ} {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hp : 0 ≤ p) (hpS : p ≤ flatS d)
    (hfeas : 0 ≤ feasiblePoly d (pairRoot d p))
    (hmass : ∀ ω, 0 ≤ mass ω) (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hprior : General.prior mass B = p)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y d ≤ nonlinearG d p := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hl0, hlE⟩ := pairRoot_mem hd hd1 hp hpS
  obtain ⟨hM, had, hc0, hc1⟩ := dual_parameter_facts hd hd1 hl0 hlE
  have hbound : 2 * (1 - dualC d (pairRoot d p)) * forecastE d / d ≤
      dualA d (pairRoot d p) :=
    (dual_bound_iff_feasible hd0 hM).mpr hfeas
  have hupper := calibrated_dual_expectation_bound (mass := mass) (B := B) (X := X) (Y := Y)
    (d := d) (l := pairRoot d p) hmass hmass1 hX hY hd hd1 hl0 hlE hbound
    hX0 hX1 hY0 hY1
  rw [hprior] at hupper
  have hpair : pairPrior d (pairRoot d p) = p := pairPrior_pairRoot hd0 hp
  have hh0 : 0 < high d (pairRoot d p) := by
    unfold high
    linarith
  have hden : pairRoot d p + high d (pairRoot d p) ≠ 0 := by
    unfold high
    linarith
  have hdual := pairPrior_dual_eq (d := d) (l := pairRoot d p) hh0.ne' hden hM.ne'
  rw [hpair] at hdual
  have hg := nonlinearG_pairPrior hd hd1 hl0 hlE
  rw [hpair] at hg
  rw [hdual, ← hg] at hupper
  exact hupper

end

end KiwiLean.S0512
