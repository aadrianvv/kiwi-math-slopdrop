import P3aEffectiveCrossCheck
import P3aEffectiveBooleanTest
import P3aOnsetCertificateSufficiency
import P3aOnsetCandidateValidity

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

abbrev OnsetMahlerCode := ℕ × IntPolyCode × IntPolyCode

/-- Finite acceptance certificate for one normalized numerator. -/
def onsetCertificateCheck {d : ℕ} (w : Fin d → ℕ) (Q : IntPolyCode) (C : OnsetMahlerCode) : Bool :=
  let (β,M,K) := C
  decide (1<β ∧ M.coeff 0=1 ∧ K.coeff 0=1) &&
    onsetCrossCheck w β M K Q &&
    mahlerCodeBooleanTest (max M.length K.length) β K M

theorem onsetCertificateCheck_iff {d : ℕ} (w : Fin d → ℕ) (Q : IntPolyCode) (β : ℕ)
    (M K : IntPolyCode) :
    onsetCertificateCheck w Q (β,M,K) = true ↔
      (1<β ∧ M.coeff 0=1 ∧ K.coeff 0=1) ∧
        onsetCrossCheck w β M K Q = true ∧
        mahlerCodeBooleanTest (max M.length K.length) β K M = true := by
  simp only [onsetCertificateCheck,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem onset_code_degree_bounds {β : ℕ} (hβ : 1 < β) (M K : IntPolyCode) :
    K.poly.natDegree ≤ (β-1)*max M.length K.length ∧ M.poly.natDegree ≤ max M.length K.length := by
  have H := Nat.mul_le_mul_right (max M.length K.length) (show 1 ≤ β-1 by omega)
  rw [one_mul] at H
  exact ⟨K.degree_le_pred_length.trans ((Nat.sub_le _ _).trans ((le_max_right _ _).trans H)),
    M.degree_le_pred_length.trans ((Nat.sub_le _ _).trans (le_max_left _ _))⟩

/-- A passed test produces an actual normalized representing set, with the
weighted product exactly equal to the candidate numerator. -/
theorem onsetCertificateCheck_sound {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (Q : IntPolyCode) (hQ0 : Q.coeff 0=1) (C : OnsetMahlerCode)
    (hC : onsetCertificateCheck w Q C = true) :
    ∃ A : Set ℕ, 0 ∈ A ∧
      (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
          (Q.poly:ℤ⟦X⟧) := by
  classical
  obtain ⟨β,M,K⟩ := C
  obtain ⟨⟨hβ,hM0,hK0⟩,hcross,hbool⟩ := (onsetCertificateCheck_iff w Q β M K).mp hC
  let G : ℤ⟦X⟧ := PowerSeries.mk (effectiveMahlerCoeff β K.coeff)
  have he : (⇑K.poly.coeff : ℕ → ℤ) = K.coeff := funext (IntPolyCode.coeff_poly K)
  have hg := effectiveMahlerSeries_eq hβ K.poly (by simpa only [IntPolyCode.coeff_poly] using hK0)
  rw [he] at hg
  have hGc : PowerSeries.constantCoeff G=1 := hg.1
  have hGu : IsUnit G := PowerSeries.isUnit_iff_constantCoeff.mpr (hGc ▸ isUnit_one)
  obtain ⟨G',eqG⟩ := hGu
  have hG' : (G':ℤ⟦X⟧)=(K.poly:ℤ⟦X⟧)*PowerSeries.expand β (by omega) (G':ℤ⟦X⟧) := by
    rw [eqG]
    exact hg.2
  obtain ⟨hK,hM⟩ := onset_code_degree_bounds hβ M K
  have H := (mahlerCodeBooleanTest_correct hβ _ K M G' (eqG.symm ▸ hGc) hG' hK hM).mp hbool
  let F : ℤ⟦X⟧ := (M.poly:ℤ⟦X⟧)*G
  rw [eqG] at H
  have hF0 : PowerSeries.constantCoeff F=1 := by simp [F,hM0,hGc]
  let A : Set ℕ := {n | PowerSeries.coeff n F = 1}
  have heq : characteristicSeries A = F := by
    ext n
    simp only [characteristicSeries,PowerSeries.coeff_mk,A,Set.mem_ofPred_eq]
    rcases H n with h|h <;> change PowerSeries.coeff n F = _ at h <;> simp [h]
  refine ⟨A,?_,?_⟩
  · change PowerSeries.coeff 0 F=1
    rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [heq]
    exact weighted_mahler_polynomial_cross_sufficient w hw hβ F G M.poly K.poly Q.poly
      (by simpa only [IntPolyCode.coeff_poly] using hM0)
      (by simpa only [IntPolyCode.coeff_poly] using hQ0) hGc rfl hg.2
      ((onsetCrossCheck_correct w hw (Nat.zero_lt_one.trans hβ) M K Q).mp hcross)

#print axioms onsetCertificateCheck_sound
end KiwiLean.P3a
