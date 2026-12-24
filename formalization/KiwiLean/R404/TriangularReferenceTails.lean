import KiwiLean.R404.TriangularCardinalityProfiles
import KiwiLean.R404.TriangularPublishedFiniteTail

/-! R404 §6: the explicit characteristic reference scale T and
ordinary radius estimates at its last dyadic scale. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

def referenceRadius (p : Set.Icc (0:ℝ) 1) : ℝ := |(p:ℝ)-1/2|^(-(4/3:ℝ))
def referenceParameter (p : Set.Icc (0:ℝ) 1) : ℝ := if (1/2:ℝ) ≤ p.val then 1 else -1

theorem referenceParameter_cases (p : Set.Icc (0:ℝ) 1) :
    referenceParameter p = 1 ∨ referenceParameter p = -1 := by
  unfold referenceParameter
  split <;> simp

theorem referenceRadius_ge_one (p : Set.Icc (0:ℝ) 1) (hp : (p:ℝ) ≠ 1/2) :
    1 ≤ referenceRadius p := by
  have H : 0 < |(p:ℝ)-1/2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  have J : |(p:ℝ)-1/2| ≤ 1 := abs_le.mpr ⟨by linarith [p.property.1],by linarith [p.property.2]⟩
  simpa only [referenceRadius,Real.one_rpow] using
    Real.rpow_le_rpow_of_nonpos H J (by norm_num : -(4/3:ℝ) ≤ 0)

theorem probability_reference_eq (p : Set.Icc (0:ℝ) 1) :
    nearCriticalProbability (referenceParameter p) (referenceRadius p) = p := by
  have h : (referenceRadius p)^(-(3/4:ℝ)) = |(p:ℝ)-1/2| := by
    rw [referenceRadius,← Real.rpow_mul (abs_nonneg _),show (-(4/3:ℝ))*(-(3/4:ℝ))=1 by norm_num,
      Real.rpow_one]
  have E : (1/2:ℝ) + referenceParameter p * (referenceRadius p)^(-(3/4:ℝ)) = p.val := by
    rw [h,referenceParameter]
    split
    · rw [abs_of_nonneg (by linarith),one_mul]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  exact Subtype.ext (E ▸ nearCriticalProbability_eq (E.symm ▸ p.property))

theorem abs_cardinalityParameter_eq_ratio (p : Set.Icc (0:ℝ) 1) (hp : (p:ℝ) ≠ 1/2) (n : ℕ) :
    |cardinalityParameter n p| = ((n:ℝ)/(referenceRadius p)^volumeExponent)^parameterExponent := by
  have hp0 : 0 < |(p:ℝ)-1/2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  have hT : 0 ≤ referenceRadius p := (zero_le_one.trans (referenceRadius_ge_one p hp))
  have hs : volumeExponent*parameterExponent = (3/4:ℝ) := by
    norm_num [volumeExponent,parameterExponent]
  have H : (referenceRadius p)^(3/4:ℝ) = |(p:ℝ)-1/2|⁻¹ := by
    rw [referenceRadius,← Real.rpow_mul hp0.le,show (-(4/3:ℝ))*(3/4:ℝ) = -1 by norm_num,Real.rpow_neg_one]
  rw [cardinalityParameter,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.div_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hT _),← Real.rpow_mul hT,hs,H,
    div_inv_eq_mul,mul_comm]

theorem reference_pow_le_of_outside (p : Set.Icc (0:ℝ) 1) (hp : (p:ℝ) ≠ 1/2)
    (n : ℕ) (hn : 1 ≤ |cardinalityParameter n p|) : (referenceRadius p)^volumeExponent ≤ (n:ℝ) := by
  have hT : 0 < referenceRadius p := zero_lt_one.trans_le (referenceRadius_ge_one p hp)
  rw [abs_cardinalityParameter_eq_ratio p hp] at hn
  by_contra! h
  have hz : (n:ℝ)/(referenceRadius p)^volumeExponent < 1 := (div_lt_one (Real.rpow_pos_of_pos hT _)).mpr h
  exact (not_lt_of_ge hn) (Real.rpow_lt_one (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hT.le _))
    hz (by norm_num [parameterExponent_eq]))

structure FiniteRadiusAt (p : Set.Icc (0:ℝ) 1) (T A B c : ℝ) : Prop where
  arm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ T →
    (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent)
  outer : ∀ u : ℝ, T ≤ u →
    (siteLaw p).real (terminalShell clusterRadius u) ≤
      B*T^(-armExponent)*Real.exp (-(c*(u/T)))

def ReferenceRectangleInputs : Prop :=
  ∃ A B c : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 < c ∧
    ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 →
      SubcriticalTailInputs p (referenceRadius p) A B c ∨
      SupercriticalTailInputs p (referenceRadius p) A B c

theorem reference_tails_of_rectangle (h : ReferenceRectangleInputs) :
    ∃ K C c : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 0 < c ∧
     ∀ p : Set.Icc (0:ℝ) 1, (p:ℝ) ≠ 1/2 → FiniteRadiusAt p (referenceRadius p) K C c := by
  obtain ⟨A,B,c,hA,hB,hc,h⟩ := h
  let C₀ := subcriticalLargeTailConstant A B c
  let C₁ := supercriticalLargeTailConstant A B c
  have hc₀ : 0 ≤ C₀ := (by positivity : 0 ≤ (8:ℝ)^armExponent*Real.exp c).trans (le_max_right _ _)
  refine ⟨A,max C₀ C₁,c/8,hA,hc₀.trans (le_max_left _ _),by positivity,?_⟩
  intro p hp
  have hT := referenceRadius_ge_one p hp
  rcases h p hp with hSub | hSuper
  · refine ⟨?_,?_⟩
    · intro L hL hLT
      simpa only [origin_fullPlaneArm_eq_radius hL] using hSub.inner_arm L hL hLT
    · intro u hu
      exact (subcritical_large_finiteRadius_tail hT hu hA hB hc p hSub).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))
  · refine ⟨?_,?_⟩
    · intro L hL hLT
      simpa only [origin_fullPlaneArm_eq_radius hL] using hSuper.inner_arm L hL hLT
    · intro u hu
      exact (supercritical_large_finiteRadius_tail hT hu hA hB hc p hSuper).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))

theorem finiteRadiusAt_dyadic (p : Set.Icc (0:ℝ) 1) {T A B c : ℝ} {N : ℕ}
    (hA : 0 ≤ A) (hc : 0 < c) (hN : (2:ℝ)^N ≤ T) (hT : T < (2:ℝ)^(N+1))
    (h : FiniteRadiusAt p T A B c) :
    FiniteRadiusAt p ((2:ℝ)^N) A (max B (A*Real.exp c)) (c/2) := by
  let r : ℝ := (2:ℝ)^N
  have hr : 0 < r := by dsimp [r]; positivity
  have hT0 : 0 < T := hr.trans_le hN
  have ht : T ≤ 2*r := by simpa only [r,pow_succ,mul_comm] using hT.le
  refine ⟨fun L hL hLr => h.arm L hL (hLr.trans hN),?_⟩
  intro u hu
  have hu0 : 0 ≤ u := (hr.trans_le hu).le
  by_cases huT : T ≤ u
  · have Hexp : c/2*(u/r) ≤ c*(u/T) := calc
      _ = c*u/(2*r) := by ring
      _ ≤ c*u/T := div_le_div_of_nonneg_left (mul_nonneg hc.le hu0) hT0 ht
      _ = _ := by ring
    calc
      _ ≤ B*T^(-armExponent)*Real.exp (-(c*(u/T))) := h.outer u huT
      _ ≤ max B (A*Real.exp c)*r^(-armExponent)*Real.exp (-(c/2*(u/r))) := by
        have hK : 0 ≤ max B (A*Real.exp c) := (mul_nonneg hA (Real.exp_pos _).le).trans (le_max_right _ _)
        exact mul_le_mul
          (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos hr hN (by norm_num [armExponent]))
            (Real.rpow_nonneg hT0.le _) hK)
          (Real.exp_le_exp.mpr (neg_le_neg Hexp)) (Real.exp_pos _).le
          (mul_nonneg hK (Real.rpow_nonneg hr.le _))
  · let L : ℕ := 2^N
    have hL : 0 < L := by dsimp [L]; positivity
    have hLr : (L:ℝ) = r := by simp [L,r]
    have hSub : terminalShell clusterRadius u ⊆ {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} := by
      intro ω hω
      have H := (ENNReal.ofReal_le_ofReal (show (L:ℝ) ≤ u by simpa only [hLr] using hu)).trans hω.1
      rwa [ENNReal.ofReal_natCast] at H
    have ex : c/2*(u/r) ≤ c := by
      have hu2 : u/r ≤ 2 := (div_le_iff₀ hr).mpr (by linarith only [lt_of_not_ge huT,ht])
      nlinarith only [hu2,hc.le]
    have hm : A ≤ max B (A*Real.exp c) * Real.exp (-(c/2*(u/r))) := by
      calc
        _ = (A*Real.exp c)*Real.exp (-c) := by rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
        _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (neg_le_neg ex))
          (Real.exp_pos _).le ((mul_nonneg hA (Real.exp_pos _).le).trans (le_max_right _ _))
    calc
      _ ≤ (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} := measureReal_mono hSub (measure_ne_top _ _)
      _ ≤ A*r^(-armExponent) := by simpa only [hLr] using h.arm L hL (show (L:ℝ) ≤ T by simpa only [hLr] using hN)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hr.le _)).trans_eq (by ring)

theorem diff_abs_le_of_pointBound (q : ℕ → ℝ) (j n : ℕ) (C : ℝ)
    (h : ∀ l ≥ n, |q l| ≤ C) : ∀ l ≥ n, |diff j q l| ≤ (2:ℝ)^j*C := by
  induction j with
  | zero => simpa only [diff,pow_zero,one_mul] using h
  | succ j ih =>
    intro l hl
    rw [diff]
    calc
      _ ≤ |diff j q (l+1)|+|diff j q l| := abs_sub _ _
      _ ≤ (2:ℝ)^j*C+2^j*C := add_le_add (ih _ (hl.trans (Nat.le_succ _))) (ih _ hl)
      _ = _ := by rw [pow_succ]; ring

theorem fullVolumeMass_le_finiteVolumeTail (p : Set.Icc (0:ℝ) 1) {l n : ℕ} (h : n ≤ l) :
    fullVolumeMass p l ≤ (siteLaw p).real {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤} := by
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  have H : clusterVolume ω = (l : ℕ∞) := hω
  rw [Set.mem_ofPred,H]
  exact ⟨by exact_mod_cast h, ENat.natCast_ne_top _⟩

#print axioms finiteRadiusAt_dyadic
#print axioms reference_tails_of_rectangle

end KiwiLean.R404.Triangular

