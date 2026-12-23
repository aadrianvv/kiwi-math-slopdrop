module

public import KiwiLean.S0512.Unconstrained

@[expose] public section

namespace KiwiLean.S0512

noncomputable section

def finiteDisagreementValues (d p : ℝ) : Set ℝ :=
  {g | ∃ (π : ℝ) (_L : FiniteAttainingLaw d π g), min π (1 - π) = p}

def finiteFixedPriorSup (d p : ℝ) : ℝ :=
  sSup (finiteDisagreementValues d p)

def FiniteLawUpper (d p C : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (mass : Ω → ℝ) (B : Ω → Bool) (X Y : Ω → ℝ),
    (∀ ω, 0 ≤ mass ω) → General.expectation mass (fun _ ↦ 1) = 1 →
    General.PointCalibrated mass B X → General.PointCalibrated mass B Y →
    (∀ ω, 0 ≤ X ω) → (∀ ω, X ω ≤ 1) →
    (∀ ω, 0 ≤ Y ω) → (∀ ω, Y ω ≤ 1) →
    min (General.prior mass B) (1 - General.prior mass B) = p →
    General.disagreement mass X Y d ≤ C

lemma values_upper_of_finiteLawUpper {d p C : ℝ} (h : FiniteLawUpper d p C) :
    ∀ g ∈ finiteDisagreementValues d p, g ≤ C := by
  rintro g ⟨π, L, hπ⟩
  have hu := @h L.Ω L.inst L.mass L.B L.X L.Y L.mass_nonneg L.mass_total
    L.calibratedX L.calibratedY L.X_nonneg L.X_le_one L.Y_nonneg L.Y_le_one (by
      rwa [L.prior_eq])
  rwa [L.disagreement_eq] at hu

lemma finiteFixedPriorSup_eq_of_upper {d p C : ℝ}
    (hatt : C ∈ finiteDisagreementValues d p) (hupper : FiniteLawUpper d p C) :
    finiteFixedPriorSup d p = C := by
  have hu := values_upper_of_finiteLawUpper hupper
  have hne : (finiteDisagreementValues d p).Nonempty := ⟨C, hatt⟩
  have hbdd : BddAbove (finiteDisagreementValues d p) := ⟨C, hu⟩
  unfold finiteFixedPriorSup
  exact le_antisymm (csSup_le hne hu) (le_csSup hbdd hatt)

lemma mem_finiteDisagreementValues_self {d p g : ℝ}
    (L : FiniteAttainingLaw d p g) (hp : p ≤ 1 / 2) :
    g ∈ finiteDisagreementValues d p := by
  refine ⟨p, L, ?_⟩
  rw [min_eq_left (by linarith)]

lemma mem_finiteDisagreementValues_reflect {d p g : ℝ}
    (L : FiniteAttainingLaw d p g) (hp : p ≤ 1 / 2) :
    g ∈ finiteDisagreementValues d p := by
  refine ⟨1 - p, L.reflect, ?_⟩
  rw [show 1 - (1 - p) = p by ring, min_eq_right (by linarith)]

lemma calibrated_nonlinear_upper_of_min_of_feasible {Ω : Type*} [Fintype Ω]
    {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ} {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hp : 0 ≤ p) (hpS : p ≤ flatS d)
    (hfeas : 0 ≤ feasiblePoly d (pairRoot d p))
    (hmass : ∀ ω, 0 ≤ mass ω) (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hmin : min (General.prior mass B) (1 - General.prior mass B) = p)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y d ≤ nonlinearG d p := by
  rcases le_total (General.prior mass B) (1 - General.prior mass B) with h | h
  · rw [min_eq_left h] at hmin
    exact calibrated_nonlinear_upper_of_feasible hd hd1 hp hpS hfeas
      hmass hmass1 hX hY hmin hX0 hX1 hY0 hY1
  · rw [min_eq_right h] at hmin
    have hu := calibrated_nonlinear_upper_of_feasible (mass := mass) (B := reflectB B)
      (X := reflectForecast X) (Y := reflectForecast Y) (p := p) hd hd1 hp hpS hfeas
      hmass hmass1 (pointCalibrated_reflectB hX) (pointCalibrated_reflectB hY)
      (by simpa only [prior_reflectB_eq_one_sub hmass1] using hmin)
      (reflectForecast_nonneg hX1) (reflectForecast_le_one hX0)
      (reflectForecast_nonneg hY1) (reflectForecast_le_one hY0)
    rwa [disagreement_reflectForecast] at hu

lemma calibrated_affine_upper_of_min {Ω : Type*} [Fintype Ω]
    {mass : Ω → ℝ} {B : Ω → Bool} {X Y : Ω → ℝ} {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hmass : ∀ ω, 0 ≤ mass ω) (hmass1 : General.expectation mass (fun _ ↦ 1) = 1)
    (hX : General.PointCalibrated mass B X) (hY : General.PointCalibrated mass B Y)
    (hmin : min (General.prior mass B) (1 - General.prior mass B) = p)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1) :
    General.disagreement mass X Y d ≤ affineG d p := by
  rcases le_total (General.prior mass B) (1 - General.prior mass B) with h | h
  · rw [min_eq_left h] at hmin
    exact calibrated_affine_upper hd hd2 hmass hmass1 hX hY hmin hX0 hX1 hY0 hY1
  · rw [min_eq_right h] at hmin
    have hu := calibrated_affine_upper (mass := mass) (B := reflectB B)
      (X := reflectForecast X) (Y := reflectForecast Y) (p := p) hd hd2
      hmass hmass1 (pointCalibrated_reflectB hX) (pointCalibrated_reflectB hY)
      (by simpa only [prior_reflectB_eq_one_sub hmass1] using hmin)
      (reflectForecast_nonneg hX1) (reflectForecast_le_one hX0)
      (reflectForecast_nonneg hY1) (reflectForecast_le_one hY0)
    rwa [disagreement_reflectForecast] at hu

lemma flatS_le_half_of_two_thirds {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hd2 : 2 / 3 ≤ d) : flatS d ≤ 1 / 2 := by
  have hA : 0 < 1 + forecastE d := by
    unfold forecastE
    linarith
  unfold flatS
  rw [div_le_iff₀ hA]
  unfold forecastE at *
  linarith

lemma half_le_flatS_of_le_two_thirds {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hd2 : d ≤ 2 / 3) : 1 / 2 ≤ flatS d := by
  have hA : 0 < 1 + forecastE d := by
    unfold forecastE
    linarith
  unfold flatS
  rw [le_div_iff₀ hA]
  unfold forecastE at *
  linarith

lemma flatS_le_flatP_of_two_thirds {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hd2 : 2 / 3 ≤ d) : flatS d ≤ flatP d := by
  rw [flatP_eq_one_sub_flatS hd hd1]
  linarith [flatS_le_half_of_two_thirds hd hd1 hd2]

lemma flatP_le_flatS_of_le_two_thirds {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hd2 : d ≤ 2 / 3) : flatP d ≤ flatS d := by
  rw [flatP_eq_one_sub_flatS hd hd1]
  linarith [half_le_flatS_of_le_two_thirds hd hd1 hd2]

lemma half_le_flatP_of_two_thirds {d : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (hd2 : 2 / 3 ≤ d) : 1 / 2 ≤ flatP d := by
  rw [flatP_eq_one_sub_flatS hd hd1]
  linarith [flatS_le_half_of_two_thirds hd hd1 hd2]

lemma finiteFixedPriorSup_nonlinear_of_two_thirds {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hd2 : 2 / 3 ≤ d)
    (hp0 : 0 ≤ p) (hpS : p ≤ flatS d) :
    finiteFixedPriorSup d p = nonlinearG d p := by
  have hpHalf : p ≤ 1 / 2 := hpS.trans (flatS_le_half_of_two_thirds hd hd1 hd2)
  apply finiteFixedPriorSup_eq_of_upper
    (mem_finiteDisagreementValues_self (nonlinearFiniteLaw hd hd1 hp0 hpS) hpHalf)
  intro Ω inst mass B X Y hmass hmass1 hX hY hX0 hX1 hY0 hY1 hmin
  exact calibrated_nonlinear_upper_of_min_of_feasible (mass := mass) (B := B) (X := X) (Y := Y)
    hd hd1 hp0 hpS (feasiblePairRoot_of_e_le_third (by unfold forecastE; linarith))
    hmass hmass1 hX hY hmin hX0 hX1 hY0 hY1

lemma finiteFixedPriorSup_flat_of_two_thirds {d p : ℝ}
    (hd : 1 / 2 < d) (hd1 : d < 1) (hd2 : 2 / 3 ≤ d)
    (hpS : flatS d ≤ p) (hpHalf : p ≤ 1 / 2) :
    finiteFixedPriorSup d p = flatS d := by
  have hSP := flatS_le_flatP_of_two_thirds hd hd1 hd2
  have hlaw := flatFiniteLaw (p := p) hd hd1
    (by simpa only [min_eq_left hSP] using hpS)
    (by simpa only [max_eq_right hSP] using
      hpHalf.trans (half_le_flatP_of_two_thirds hd hd1 hd2))
  apply finiteFixedPriorSup_eq_of_upper (mem_finiteDisagreementValues_self hlaw hpHalf)
  intro Ω inst mass B X Y hmass hmass1 hX hY hX0 hX1 hY0 hY1 _hmin
  exact calibrated_unconstrained_upper (mass := mass) (B := B) (X := X) (Y := Y)
    hd hd1 hmass hmass1 hX hY hX0 hX1 hY0 hY1

lemma finiteFixedPriorSup_nonlinear_of_le_threshold {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3) (hp0 : 0 ≤ p) (hp : p ≤ thresholdP d) :
    finiteFixedPriorSup d p = nonlinearG d p := by
  have hd1 : d < 1 := by linarith
  have hpS : p ≤ flatS d := hp.trans (thresholdP_le_flatS hd hd2)
  have hpHalf : p ≤ 1 / 2 := hp.trans
    ((thresholdP_lt_flatP hd hd2).le.trans (flatP_lt_half hd hd2).le)
  apply finiteFixedPriorSup_eq_of_upper
    (mem_finiteDisagreementValues_self (nonlinearFiniteLaw hd hd1 hp0 hpS) hpHalf)
  intro Ω inst mass B X Y hmass hmass1 hX hY hX0 hX1 hY0 hY1 hmin
  exact calibrated_nonlinear_upper_of_min_of_feasible (mass := mass) (B := B) (X := X) (Y := Y)
    hd hd1 hp0 hpS (feasiblePairRoot_of_le_thresholdP hd hd2 hp0 hp)
    hmass hmass1 hX hY hmin hX0 hX1 hY0 hY1

lemma finiteFixedPriorSup_affine {d p : ℝ} (hd : 1 / 2 < d) (hd2 : d < 2 / 3)
    (hp0 : thresholdP d ≤ p) (hpP : p ≤ flatP d) :
    finiteFixedPriorSup d p = affineG d p := by
  have hpHalf : p ≤ 1 / 2 := hpP.trans (flatP_lt_half hd hd2).le
  apply finiteFixedPriorSup_eq_of_upper
    (mem_finiteDisagreementValues_self (affineFiniteLaw hd hd2 hp0 hpP) hpHalf)
  intro Ω inst mass B X Y hmass hmass1 hX hY hX0 hX1 hY0 hY1 hmin
  exact calibrated_affine_upper_of_min (mass := mass) (B := B) (X := X) (Y := Y)
    hd hd2 hmass hmass1 hX hY hmin hX0 hX1 hY0 hY1

lemma finiteFixedPriorSup_flat_of_le_two_thirds {d p : ℝ}
    (hd : 1 / 2 < d) (hd2 : d < 2 / 3) (hpP : flatP d ≤ p) (hpHalf : p ≤ 1 / 2) :
    finiteFixedPriorSup d p = flatS d := by
  have hd1 : d < 1 := by linarith
  have hPS := flatP_le_flatS_of_le_two_thirds hd hd1 hd2.le
  have hlaw := flatFiniteLaw (p := p) hd hd1
    (by simpa only [min_eq_right hPS] using hpP)
    (by simpa only [max_eq_left hPS] using
      hpHalf.trans (half_le_flatS_of_le_two_thirds hd hd1 hd2.le))
  apply finiteFixedPriorSup_eq_of_upper (mem_finiteDisagreementValues_self hlaw hpHalf)
  intro Ω inst mass B X Y hmass hmass1 hX hY hX0 hX1 hY0 hY1 _hmin
  exact calibrated_unconstrained_upper (mass := mass) (B := B) (X := X) (Y := Y)
    hd hd1 hmass hmass1 hX hY hX0 hX1 hY0 hY1

lemma finiteFixedPriorSup_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    finiteFixedPriorSup (1 / 2) p = 2 * p := by
  apply finiteFixedPriorSup_eq_of_upper
    (mem_finiteDisagreementValues_self (halfFiniteLaw hp0 hp1) hp1)
  intro Ω inst mass B X Y hmass hmass1 hX hY hX0 hX1 hY0 hY1 hmin
  have hu := calibrated_half_upper_min (mass := mass) (B := B) (X := X) (Y := Y)
    hmass hmass1 hX hY hX0 hX1 hY0 hY1
  rwa [hmin] at hu

lemma finiteFixedPriorSup_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    finiteFixedPriorSup 1 p = 0 := by
  apply finiteFixedPriorSup_eq_of_upper
    (mem_finiteDisagreementValues_self (oneFiniteLaw hp0 (by linarith)) hp1)
  intro Ω inst mass B X Y hmass hmass1 hX hY hX0 hX1 hY0 hY1 _hmin
  exact (disagreement_one_eq_zero hmass hX hY hX0 hX1 hY0 hY1).le

theorem s0512_finite_ranked_closure :
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → finiteFixedPriorSup (1 / 2) p = 2 * p) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 / 2 → finiteFixedPriorSup 1 p = 0) ∧
    (∀ d p : ℝ, 1 / 2 < d → d < 1 → 0 ≤ p → p ≤ 1 / 2 →
      finiteFixedPriorSup d p =
        if 2 / 3 ≤ d then
          if p ≤ flatS d then nonlinearG d p else flatS d
        else
          if p ≤ thresholdP d then nonlinearG d p
          else if p ≤ flatP d then affineG d p else flatS d) := by
  refine ⟨(by intro p hp0 hp1; exact finiteFixedPriorSup_half hp0 hp1),
    (by intro p hp0 hp1; exact finiteFixedPriorSup_one hp0 hp1), ?_⟩
  intro d p hd hd1 hp0 hpHalf
  by_cases hd2 : 2 / 3 ≤ d
  · simp only [hd2, ↓reduceIte]
    by_cases hpS : p ≤ flatS d
    · simp only [hpS, ↓reduceIte]
      exact finiteFixedPriorSup_nonlinear_of_two_thirds hd hd1 hd2 hp0 hpS
    · simp only [hpS, ↓reduceIte]
      exact finiteFixedPriorSup_flat_of_two_thirds hd hd1 hd2 (le_of_not_ge hpS) hpHalf
  · have hd2' : d < 2 / 3 := lt_of_not_ge hd2
    simp only [hd2, ↓reduceIte]
    by_cases hp0' : p ≤ thresholdP d
    · simp only [hp0', ↓reduceIte]
      exact finiteFixedPriorSup_nonlinear_of_le_threshold hd hd2' hp0 hp0'
    · simp only [hp0', ↓reduceIte]
      by_cases hpP : p ≤ flatP d
      · simp only [hpP, ↓reduceIte]
        exact finiteFixedPriorSup_affine hd hd2' (le_of_not_ge hp0') hpP
      · simp only [hpP, ↓reduceIte]
        exact finiteFixedPriorSup_flat_of_le_two_thirds hd hd2' (le_of_not_ge hpP) hpHalf

end

end KiwiLean.S0512
