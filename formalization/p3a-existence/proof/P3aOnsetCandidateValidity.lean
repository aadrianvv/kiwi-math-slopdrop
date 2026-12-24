import P3aOnsetReconstruct
import P3aOnsetUniqueness
import P3aOnsetCandidateNumerators

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- Coefficients of Q/(1-X), by prefix sums without dividing formal series. -/
def onsetTargetCoeff (q : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n+1), q i

theorem onsetTargetSeries_numerator (Q : ℤ[X]) :
    (1-PowerSeries.X)*(PowerSeries.mk (onsetTargetCoeff Q.coeff)) = (Q:ℤ⟦X⟧) := by
  ext n
  rw [Polynomial.coeff_coe]
  cases n with
  | zero => simp [numerator_coeff_zero,onsetTargetCoeff]
  | succ n =>
    rw [numerator_coeff_succ,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
    unfold onsetTargetCoeff
    rw [Finset.sum_range_succ]
    ring

/-- A fixed normalized numerator is realizable precisely when the
effectively reconstructed integer coefficients are all Boolean. -/
theorem onset_numerator_realizable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (i₀ : ι) (h₀ : w i₀=1)
    (hother : ∀ i ≠ i₀, 1 < w i) (Q : ℤ[X]) (hQ0 : Q.coeff 0=1) :
    (∃ A : Set ℕ, 0 ∈ A ∧
       (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
           (Q:ℤ⟦X⟧)) ↔
    ∀ n, weightedReconstructCoeff w i₀ (onsetTargetCoeff Q.coeff) n = 0 ∨
      weightedReconstructCoeff w i₀ (onsetTargetCoeff Q.coeff) n = 1 := by
  let f := weightedReconstructCoeff w i₀ (onsetTargetCoeff Q.coeff)
  let F : ℤ⟦X⟧ := PowerSeries.mk f
  have hp0 : onsetTargetCoeff Q.coeff 0=1 := by simpa [onsetTargetCoeff] using hQ0
  have hF0 : PowerSeries.constantCoeff F=1 := by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [F,PowerSeries.coeff_mk]
    unfold f
    rw [weightedReconstructCoeff]
    rfl
  have hprod := weighted_reconstruction_product w hw i₀ h₀ hother _ hp0
  change (∏ i,PowerSeries.expand (w i) (hw i).ne' F) = PowerSeries.mk (onsetTargetCoeff Q.coeff) at hprod
  have hNum : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' F) = (Q:ℤ⟦X⟧) := by
    rw [hprod,onsetTargetSeries_numerator]
  constructor
  · rintro ⟨A,hA,hAQ⟩ n
    have H0 : PowerSeries.constantCoeff (characteristicSeries A)=1 := by
      simp [←PowerSeries.coeff_zero_eq_constantCoeff_apply,characteristicSeries,hA]
    have hn : (1-PowerSeries.X : ℤ⟦X⟧) ≠ 0 := by
      intro h
      have H := congrArg (PowerSeries.coeff (R := ℤ) 0) h
      simp at H
    have H := weighted_series_unique w hw i₀ h₀ hother F (characteristicSeries A) hF0 H0
      (mul_left_cancel₀ hn (hNum.trans hAQ.symm))
    have HH := congrArg (PowerSeries.coeff n) H
    simp only [F,PowerSeries.coeff_mk] at HH
    change f n=0 ∨ f n=1
    rw [HH]
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split <;> simp
  · intro hn
    let A : Set ℕ := {n | f n = 1}
    have he : characteristicSeries A = F := by
      ext n
      simp only [characteristicSeries,F,PowerSeries.coeff_mk,A,Set.mem_ofPred_eq]
      rcases hn n with h|h <;> change f n = _ at h <;> simp [h]
    refine ⟨A,?_,?_⟩
    · change f 0=1
      simpa only [←PowerSeries.coeff_zero_eq_constantCoeff_apply,F,PowerSeries.coeff_mk] using hF0
    · rw [he]
      exact hNum

#print axioms onset_numerator_realizable_iff
end KiwiLean.P3a
