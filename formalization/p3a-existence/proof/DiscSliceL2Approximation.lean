import DiscFourierFiniteApproximation
import RealFiniteFourierVariance

namespace KiwiLean.P3a
open MeasureTheory AddCircle
open scoped BigOperators

noncomputable def realDiscSlice (T : Finset ℕ) (a : ℕ→ℂ) (t : AddCircle (1:ℝ)) : ℝ :=
  (finiteFourierValue (signedSliceFrequency T) (signedSliceCoeff T a) t).re

theorem realDiscSlice_continuous (T : Finset ℕ) (a : ℕ→ℂ) :
    Continuous (realDiscSlice T a) := by
  unfold realDiscSlice finiteFourierValue
  fun_prop

theorem realDiscSlice_sdiff (T U : Finset ℕ) (h : T⊆U) (a : ℕ→ℂ) (t : AddCircle (1:ℝ)) :
    realDiscSlice U a t-realDiscSlice T a t=realDiscSlice (U\T) a t := by
  simp only [realDiscSlice,signedSlice_fourierValue,←Complex.sub_re]
  congr 1
  exact (eq_sub_of_add_eq (Finset.sum_sdiff h)).symm

theorem realDiscSlice_square (T : Finset ℕ) (hT : ∀ i ∈ T, 0 < i) (a : ℕ→ℂ) :
    ∫ t : AddCircle (1:ℝ), |realDiscSlice T a t|^2 ∂haarAddCircle =
      (∑ n∈T,‖a n‖^2)/2 := by
  unfold realDiscSlice
  rw [finite_fourier_even_two_eq_mass (signedSliceFrequency T)
    (signedSliceFrequency_injective T hT) (signedSliceCoeff T a) (signedSliceFlip T)
    (signedSliceFrequency_flip T) (signedSliceCoeff_flip T a),signedSliceCoeff_square_mass]

theorem realDiscSlice_L2_approximation (T U : Finset ℕ) (h : T⊆U) (hU : ∀ i ∈ U, 0 < i)
    (a : ℕ→ℂ) (Y : C(AddCircle (1:ℝ),ℝ)) (η : ℝ) (_hη : 0≤η)
    (hY : ∀ t,|realDiscSlice U a t-Y t|≤η) :
    (∫ t, |realDiscSlice T a t-Y t|^2 ∂haarAddCircle)≤
      2*η^2+∑ n∈U\T,‖a n‖^2 := by
  let Z := realDiscSlice T a
  let W := realDiscSlice (U\T) a
  have H (t : AddCircle (1:ℝ)) : |Z t-Y t|^2 ≤ 2*|W t|^2+2*η^2 := by
    have H := hY t
    have HE : |Z t-Y t|≤|W t|+η := by
      have hh := abs_add_le (-(W t)) (realDiscSlice U a t-Y t)
      dsimp [Z,W] at *
      rw [←realDiscSlice_sdiff T U h a t,abs_neg] at hh
      have he : -(realDiscSlice U a t-realDiscSlice T a t)+(realDiscSlice U a t-Y t) =
          realDiscSlice T a t-Y t := by ring
      rw [he] at hh
      rw [realDiscSlice_sdiff T U h a t] at hh
      exact hh.trans (add_le_add_right H _)
    have H₂ := pow_le_pow_left₀ (abs_nonneg _) HE 2
    exact H₂.trans (by nlinarith only [sq_nonneg (|W t|-η)])
  have hZ := realDiscSlice_continuous T a
  have hW := realDiscSlice_continuous (U\T) a
  have hz : Integrable (fun t => |Z t-Y t|^2) haarAddCircle :=
    ((hZ.sub Y.continuous).abs.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw : Integrable (fun t => 2*|W t|^2) haarAddCircle :=
    (continuous_const.mul (hW.abs.pow _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun _ : AddCircle (1:ℝ) => 2*η^2) haarAddCircle := integrable_const _
  have HE := integral_mono hz (hw.add hk) H
  change (∫ t, |Z t-Y t|^2 ∂haarAddCircle)≤ (∫ t,2*|W t|^2+2*η^2 ∂haarAddCircle) at HE
  rw [integral_add hw hk,integral_const_mul,integral_const,probReal_univ,one_smul] at HE
  rw [show (∫ t,|W t|^2 ∂haarAddCircle)=(∑ n∈U\T,‖a n‖^2)/2 from
    realDiscSlice_square _ (fun n hn => hU n (Finset.mem_sdiff.mp hn).1) a] at HE
  linarith only [HE]

#print axioms realDiscSlice_L2_approximation
end KiwiLean.P3a
