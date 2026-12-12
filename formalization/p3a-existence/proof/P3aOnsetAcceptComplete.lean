import P3aOnsetAcceptCertificate
import ExactP3aPolynomialMahler
import P3aMahlerWeightedPolynomial

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

/-- An actually realizable normalized numerator always has a finite
certificate that the executable acceptance test recognizes. -/
theorem onsetCertificateCheck_complete {d : ℕ} (hd : 1<d) (w : Fin d → ℕ)
    (hw : ∀ i, 0<w i) (Q : IntPolyCode) (c : ℕ) (hc : 0<c) (hQ1 : Q.poly.eval 1=c)
    (A : Set ℕ) (hA : 0∈A)
    (hAQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
          (Q.poly:ℤ⟦X⟧)) :
    ∃ C, onsetCertificateCheck w Q C = true := by
  let N := Q.poly.natDegree
  have hcount := (actual_numerator_degree_iff w hw A N c Q.poly hQ1 hAQ).mp le_rfl
  have hd' : 1 < Fintype.card (Fin d) := by simpa only [Fintype.card_fin] using hd
  obtain ⟨_,_,β,hβ,_,M,K,G,_,_,_,_,_,hM0,hG0,hM,hG⟩ :=
    normalized_counts_have_polynomial_mahler_form hd' w hw A hA N c hc hcount
  have hK0 : K.coeff 0=1 := by
    have H := congrArg (PowerSeries.constantCoeff (R := ℤ)) hG
    simpa [PowerSeries.constantCoeff_expand,hG0] using H.symm
  obtain ⟨MC,hMC⟩ := IntPolyCode.exists_code M
  obtain ⟨KC,hKC⟩ := IntPolyCode.exists_code K
  refine ⟨(β,MC,KC),(onsetCertificateCheck_iff w Q β MC KC).mpr ⟨⟨hβ,?_,?_⟩,?_,?_⟩⟩
  · rw [←IntPolyCode.coeff_poly,hMC,hM0]
  · rw [←IntPolyCode.coeff_poly,hKC,hK0]
  · apply (onsetCrossCheck_correct w hw (Nat.zero_lt_one.trans hβ) MC KC Q).mpr
    rw [hMC,hKC]
    exact weighted_mahler_polynomial_cross w hw (by omega) (characteristicSeries A) (G:ℤ⟦X⟧)
      M K Q.poly hG0 hM hG hAQ
  · obtain ⟨hKd,hMd⟩ := onset_code_degree_bounds hβ MC KC
    apply (mahlerCodeBooleanTest_correct hβ _ KC MC G hG0 (by rw [hKC]; exact hG) hKd hMd).mpr
    rw [hMC,←hM]
    intro n
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split <;> simp

#print axioms onsetCertificateCheck_complete
end KiwiLean.P3a
