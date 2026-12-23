module

public import KiwiLean.S0512.Construction
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace KiwiLean.S0512

noncomputable section

lemma flatP_pos {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) : 0 < flatP d := by
  unfold flatP
  exact div_pos (by linarith) (by linarith)

lemma flatP_lt_half {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    flatP d < 1 / 2 := by
  unfold flatP
  rw [div_lt_iff₀ (by linarith : 0 < 2 - d)]
  linarith

lemma thresholdP_pos {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    0 < thresholdP d := by
  obtain ⟨hL, hLe⟩ := thresholdL_mem hd hd2
  have hh : 0 < high d (thresholdL d) := by
    unfold high
    linarith
  have hden : 0 < thresholdL d + high d (thresholdL d) := by
    unfold high
    linarith
  unfold thresholdP pairPrior
  exact div_pos (mul_pos (mul_pos (by norm_num) hL) hh) hden

lemma thresholdP_lt_flatP {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    thresholdP d < flatP d := by
  obtain ⟨hL0, hLe⟩ := thresholdL_mem hd hd2
  have hd0 : 0 < d := by linarith
  have he3 : 1 / 3 < forecastE d := by
    unfold forecastE
    linarith
  have he2 : forecastE d < 1 / 2 := by
    unfold forecastE
    linarith
  let e := forecastE d
  let r := Real.sqrt ((3 * e - 1) / 2)
  let L := e - r
  have hLdef : thresholdL d = L := by
    rfl
  have hr_sq : r ^ 2 = (3 * e - 1) / 2 := by
    dsimp [r]
    exact Real.sq_sqrt (by dsimp [e]; linarith)
  have hr0 : 0 < r := by
    dsimp [r]
    apply Real.sqrt_pos.mpr
    dsimp [e]
    linarith
  have he0 : 0 < e := by
    dsimp [e]
    unfold forecastE
    linarith
  have he3' : 1 / 3 < e := by exact he3
  have he2' : e < 1 / 2 := by exact he2
  have hA : 0 ≤ (3 * e - 1) * (e + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ e * (3 + e) * r :=
    mul_nonneg (mul_nonneg he0.le (by linarith)) hr0.le
  have hfactor : 0 < (3 * e - 1) / 2 * (1 - e) ^ 2 * (e ^ 2 + 2 * e + 2) := by
    have hne : 1 - e ≠ 0 := by linarith
    have h₃ : 0 < (3 * e - 1) / 2 := by linarith
    have h₂ : 0 < (1 - e) ^ 2 := sq_pos_of_ne_zero hne
    have hq : 0 < e ^ 2 + 2 * e + 2 := by nlinarith [sq_nonneg e]
    exact mul_pos (mul_pos h₃ h₂) hq
  have hid : (e * (3 + e) * r) ^ 2 - ((3 * e - 1) * (e + 1)) ^ 2 =
      (3 * e - 1) / 2 * (1 - e) ^ 2 * (e ^ 2 + 2 * e + 2) := by
    rw [mul_pow, hr_sq]
    ring
  have hsq : ((3 * e - 1) * (e + 1)) ^ 2 < (e * (3 + e) * r) ^ 2 := by
    nlinarith [hfactor, hid]
  have hlt : (3 * e - 1) * (e + 1) < e * (3 + e) * r :=
    (sq_lt_sq₀ hA hB).mp hsq
  have hdenL : 0 < L + high d L := by
    unfold high
    dsimp [L]
    linarith
  have hfinal : 2 * L * high d L * (2 - d) - d * (L + high d L) =
      2 * ((3 * e - 1) * (e + 1) - e * (3 + e) * r) := by
    unfold high
    dsimp [L, e]
    unfold forecastE
    dsimp [e] at hr_sq
    unfold forecastE at hr_sq
    linear_combination (2 * (2 - d)) * hr_sq
  unfold thresholdP pairPrior flatP
  rw [hLdef, div_lt_div_iff₀ hdenL (by linarith : 0 < 2 - d)]
  unfold high at hfinal ⊢
  dsimp [L, e] at hlt hfinal ⊢
  unfold forecastE at hlt hfinal ⊢
  nlinarith [hlt, hfinal]

lemma threshold_ordering {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    0 < thresholdP d ∧ thresholdP d < flatP d ∧ flatP d < 1 / 2 :=
  ⟨thresholdP_pos hd hd2, thresholdP_lt_flatP hd hd2, flatP_lt_half hd hd2⟩

lemma feasiblePoly_thresholdL {d : ℝ} (hd2 : d < 2 / 3) :
    feasiblePoly d (thresholdL d) = 0 := by
  have he3 : 1 / 3 < forecastE d := by
    unfold forecastE
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ (3 * forecastE d - 1) / 2 by linarith)
  rw [feasiblePoly_eq]
  unfold thresholdL
  nlinarith [hs]

lemma dualA_eq_of_feasiblePoly_eq {d l : ℝ} (hd : 0 < d) (hM : 0 < denom d l)
    (h : feasiblePoly d l = 0) :
    dualA d l = 2 * (1 - dualC d l) * forecastE d / d := by
  have hid := one_sub_dualC_mul_denom d l hM.ne'
  unfold dualA
  rw [div_eq_div_iff hM.ne' hd.ne']
  unfold feasiblePoly at h
  linear_combination d * h - 2 * forecastE d * hid

lemma dualA_thresholdL {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    dualA d (thresholdL d) =
      2 * (1 - dualC d (thresholdL d)) * forecastE d / d := by
  obtain ⟨hL0, hLe⟩ := thresholdL_mem hd hd2
  obtain ⟨hM, _, _, _⟩ := dual_parameter_facts hd (by linarith) hL0.le hLe.le
  exact dualA_eq_of_feasiblePoly_eq (by linarith) hM (feasiblePoly_thresholdL hd2)

lemma threshold_dual_line {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    dualA d (thresholdL d) * thresholdP d +
      dualC d (thresholdL d) * (1 - thresholdP d) =
        nonlinearG d (thresholdP d) := by
  obtain ⟨hL0, hLe⟩ := thresholdL_mem hd hd2
  obtain ⟨hM, _, _, _⟩ := dual_parameter_facts hd (by linarith) hL0.le hLe.le
  have hh : high d (thresholdL d) ≠ 0 := by
    unfold high
    linarith
  have hden : thresholdL d + high d (thresholdL d) ≠ 0 := by
    unfold high
    linarith
  unfold thresholdP
  rw [pairPrior_dual_eq hh hden hM.ne',
    nonlinearG_pairPrior hd (by linarith) hL0.le hLe.le]

lemma flatP_dual_line_of_dualA_eq {d l : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (h : dualA d l = 2 * (1 - dualC d l) * forecastE d / d) :
    dualA d l * flatP d + dualC d l * (1 - flatP d) = flatS d := by
  rw [h]
  have hd0 : 0 < d := by linarith
  have hden : 2 - d ≠ 0 := by linarith
  unfold flatP flatS forecastE
  field_simp [hd0.ne', hden]
  ring

lemma flatP_threshold_dual_line {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    dualA d (thresholdL d) * flatP d +
      dualC d (thresholdL d) * (1 - flatP d) = flatS d :=
  flatP_dual_line_of_dualA_eq hd (by linarith) (dualA_thresholdL hd hd2)

def thresholdBaseFiniteLaw {d : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    FiniteAttainingLaw d (thresholdP d) (nonlinearG d (thresholdP d)) :=
  nonlinearFiniteLaw hd (by linarith) (thresholdP_pos hd hd2).le
    (thresholdP_le_flatS hd hd2)

def affineG (d p : ℝ) : ℝ :=
  (flatP d - p) / (flatP d - thresholdP d) * nonlinearG d (thresholdP d) +
    (p - thresholdP d) / (flatP d - thresholdP d) * flatS d

lemma dual_line_eq_affineG {d p : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3) :
    dualA d (thresholdL d) * p + dualC d (thresholdL d) * (1 - p) = affineG d p := by
  have h₀ := threshold_dual_line hd hd2
  have hP := flatP_threshold_dual_line hd hd2
  have hne : flatP d - thresholdP d ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (thresholdP_lt_flatP hd hd2))
  have hslope : dualA d (thresholdL d) - dualC d (thresholdL d) =
      (flatS d - nonlinearG d (thresholdP d)) / (flatP d - thresholdP d) := by
    rw [eq_div_iff hne]
    nlinarith [h₀, hP]
  have hline : dualA d (thresholdL d) * p + dualC d (thresholdL d) * (1 - p) =
      nonlinearG d (thresholdP d) +
        (dualA d (thresholdL d) - dualC d (thresholdL d)) * (p - thresholdP d) := by
    nlinarith [h₀]
  rw [hline, hslope]
  unfold affineG
  field_simp [hne]
  ring

lemma mixWeight_eq_affine {a b p : ℝ} (hne : a ≠ b) :
    mixWeight a b p = (b - p) / (b - a) := by
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  unfold mixWeight
  field_simp [hab, hba]
  ring

lemma one_sub_mixWeight_eq_affine {a b p : ℝ} (hne : a ≠ b) :
    1 - mixWeight a b p = (p - a) / (b - a) := by
  have hab : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  unfold mixWeight
  field_simp [hab, hba]
  ring

def affineFiniteLaw {d p : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hp₀ : thresholdP d ≤ p) (hpP : p ≤ flatP d) :
    FiniteAttainingLaw d p (affineG d p) := by
  have hd1 : d < 1 := by linarith
  have hne : thresholdP d ≠ flatP d := (thresholdP_lt_flatP hd hd2).ne
  let base := thresholdBaseFiniteLaw hd hd2
  let flat := flatBaseFiniteLaw hd hd1
  let μ := mixWeight (thresholdP d) (flatP d) p
  have hμ : 0 ≤ μ ∧ μ ≤ 1 := by
    apply mixWeight_mem hne
    · simpa [min_eq_left (thresholdP_lt_flatP hd hd2).le] using hp₀
    · simpa [max_eq_right (thresholdP_lt_flatP hd hd2).le] using hpP
  have hm := base.mix flat.reflect μ hμ.1 hμ.2
  have hprior : μ * thresholdP d + (1 - μ) * (1 - flatS d) = p := by
    rw [← flatP_eq_one_sub_flatS hd hd1]
    simpa [μ] using
      (mixWeight_prior (a := thresholdP d) (b := flatP d) (p := p) hne)
  have hdis : μ * nonlinearG d (thresholdP d) + (1 - μ) * flatS d = affineG d p := by
    have hden₁ : thresholdP d - flatP d ≠ 0 := sub_ne_zero.mpr hne
    have hden₂ : flatP d - thresholdP d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    unfold affineG μ mixWeight
    field_simp [hden₁, hden₂]
    ring
  rw [hprior, hdis] at hm
  exact hm

lemma calibrated_affine_upper {Ω : Type*} [Fintype Ω]
    {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ} {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hmass : ∀ ω, 0 ≤ mass ω) (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hprior : General.prior mass B = p)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y d ≤ affineG d p := by
  have hd0 : 0 < d := by linarith
  obtain ⟨hL0, hLe⟩ := thresholdL_mem hd hd2
  obtain ⟨hM, _, _, _⟩ := dual_parameter_facts hd (by linarith) hL0.le hLe.le
  have hfeas : 0 ≤ feasiblePoly d (thresholdL d) := by
    rw [feasiblePoly_thresholdL hd2]
  have hbound : 2 * (1 - dualC d (thresholdL d)) * forecastE d / d ≤
      dualA d (thresholdL d) :=
    (dual_bound_iff_feasible hd0 hM).mpr hfeas
  have hupper := calibrated_dual_expectation_bound (mass := mass) (B := B) (X := X) (Y := Y)
    (d := d) (l := thresholdL d) hmass hmass1 hX hY hd (by linarith) hL0.le hLe.le hbound
    hX0 hX1 hY0 hY1
  rw [hprior, dual_line_eq_affineG hd hd2] at hupper
  exact hupper

end

end KiwiLean.S0512
