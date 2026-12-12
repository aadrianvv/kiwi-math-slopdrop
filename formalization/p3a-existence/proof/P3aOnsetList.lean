import P3aLeastPositiveOnset

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

/-- Each returned prefix is a finite code for a set with decidable membership. -/
def acceptedOnsetPrefixes {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (N c : ℕ) (hc : 0<c) : Finset ↥(normalizedOnsetPrefixes d N c) :=
  Finset.univ.filter fun f =>
    onsetDecideNumerator w i₀ (onsetPrefixCode d N f.val)
      (onsetSearch_terminates hd w hw i₀ h₀ hother _
        (normalizedOnsetPrefixes_spec f.property).1 c hc (normalizedOnsetPrefixes_spec f.property).2) = true

def decodeOnsetSet {d : ℕ} (w : Fin d → ℕ) (i₀ : Fin d) (Q : IntPolyCode) : Set ℕ :=
  {n | weightedReconstructCoeff w i₀ (onsetTargetCoeff Q.coeff) n=1}

def decodePositiveOnsetMember {d : ℕ} (w : Fin d → ℕ) (i₀ : Fin d) (Q : IntPolyCode) (n : ℕ) : Bool :=
  decide (0<n ∧ weightedReconstructCoeff w i₀ (onsetTargetCoeff Q.coeff) (n-1)=1)

theorem decodePositiveOnsetMember_spec {d : ℕ} (w : Fin d → ℕ) (i₀ : Fin d) (Q : IntPolyCode) (n : ℕ) :
    decodePositiveOnsetMember w i₀ Q n=true ↔ n∈(fun m : ℕ => m+1) '' decodeOnsetSet w i₀ Q := by
  unfold decodePositiveOnsetMember
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨n-1,h,by change n-1+1=n; omega⟩
  · rintro ⟨m,hm,rfl⟩
    exact ⟨Nat.succ_pos _,by simpa [decodeOnsetSet] using hm⟩

theorem decodeOnsetSet_correct {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (Q : IntPolyCode) (hQ0 : Q.coeff 0=1) (A : Set ℕ) (hA : 0∈A)
    (hAQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne'
      (characteristicSeries A))=(Q.poly:ℤ⟦X⟧)) : A=decodeOnsetSet w i₀ Q := by
  classical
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
  have hNum : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' F) = (Q.poly:ℤ⟦X⟧) := by
    rw [hprod,←onsetTargetSeries_numerator Q.poly]
    congr 2
  have H0 : PowerSeries.constantCoeff (characteristicSeries A)=1 := by
    simp [←PowerSeries.coeff_zero_eq_constantCoeff_apply,characteristicSeries,hA]
  have hn : (1-PowerSeries.X : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have H := congrArg (PowerSeries.coeff (R := ℤ) 0) h
    simp at H
  have H := weighted_series_unique w hw i₀ h₀ hother F (characteristicSeries A) hF0 H0
    (mul_left_cancel₀ hn (hNum.trans hAQ.symm))
  ext n
  have HH := congrArg (PowerSeries.coeff n) H
  simp only [F,PowerSeries.coeff_mk,characteristicSeries] at HH
  change n∈A ↔ f n=1
  rw [HH]
  split <;> simp_all

theorem acceptedDecodes_iff {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i) (N c : ℕ) (hc : 0<c)
    (A : Set ℕ) :
    (0∈A ∧ ∀ n≥N,repCount w A n=c) ↔
      ∃ f ∈ acceptedOnsetPrefixes hd w hw i₀ h₀ hother N c hc,
        A=decodeOnsetSet w i₀ (onsetPrefixCode d N f.val) := by
  constructor
  · rintro ⟨h0,hN⟩
    obtain ⟨f,hf0,hfc,hAQ⟩ :=
      actual_onset_mem_candidate_code_of_card d (Fintype.card_fin d) w hw A h0 N c hN
    let x : ↥(normalizedOnsetPrefixes d N c) := ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf0,hfc⟩⟩
    obtain ⟨hQ0,hQ1⟩ := normalizedOnsetPrefixes_spec x.property
    refine ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,decodeOnsetSet_correct w hw i₀ h₀ hother _ hQ0 A h0 hAQ⟩
    exact (onsetDecideNumerator_correct hd w hw i₀ h₀ hother _ hQ0 c hc hQ1 _).mpr ⟨A,h0,hAQ⟩
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨hQ0,hQ1⟩ := normalizedOnsetPrefixes_spec f.property
    obtain ⟨B,hB,hBQ⟩ :=
      (onsetDecideNumerator_correct hd w hw i₀ h₀ hother _ hQ0 c hc hQ1 _).mp (Finset.mem_filter.mp hf).2
    rw [←decodeOnsetSet_correct w hw i₀ h₀ hother _ hQ0 B hB hBQ]
    exact ⟨hB,(actual_numerator_degree_iff w hw B N c _ hQ1 hBQ).mp (onsetPrefixCode_degree_le _ _ _)⟩

#print axioms acceptedDecodes_iff
end KiwiLean.P3a
