import P3aActualOffBasePrimes
import P3aActualBasePrimes
import P3aNormalizeTranslation
import KiwiLean.P3aConstants

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- For the original positive common-base weights, a prescribed positive
constant is attainable exactly when its prime valuations meet both conditions. -/
theorem prescribed_constant_iff {ι : Type*} [Fintype ι] {B : Finset ℕ}
    (hz : 0 ∈ B) (hd : 2 ≤ B.card) {b c : ℕ} (hb : 1 < b) (hc : 0 < c)
    (e : ι ≃ B) (w : ι → ℕ) (hw : ∀ i, w i = b^(e i).val) :
    Achieves w c ↔
      (∀ p : ℕ, p.Prime → p ∣ b →
        FoldSumset (IsCoverExcess B) (b.factorization p) (c.factorization p)) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ b →
        ∃ u v : ℕ, c.factorization p = B.card*u + (B.card-1)*v) := by
  constructor
  · intro h
    obtain ⟨A,hAi,_,N,hcount⟩ := h
    obtain ⟨A₀,h0,hcount₀⟩ := normalized_eventual_counts_translate hAi.nonempty hcount
    have hu (i : ι) : 0 < w i := by rw [hw]; exact pow_pos (by omega) _
    have hcard : Fintype.card ι = B.card := (Fintype.card_congr e).trans (Fintype.card_coe B)
    let : Nonempty ι := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hdi : 1 < Fintype.card ι := by omega
    obtain ⟨k,hk,hk0⟩ : ∃ k ∈ B, k ≠ 0 := by
      by_contra! h
      have hh : B ⊆ {0} := by
        intro j hj
        simpa using h j hj
      have H := Finset.card_le_card hh
      simp only [Finset.card_singleton] at H
      omega
    refine ⟨normalized_counts_base_prime_necessity w hu A₀ h0 N c hc hcount₀ hb B hz hk hk0 e hw,?_⟩
    obtain ⟨b',e',_,hweights,hout⟩ :=
      normalized_counts_off_base_prime_necessity hdi w hu A₀ h0 N c hc hcount₀
    intro p hp hpb
    let i := e.symm ⟨k,hk⟩
    have hi : (e i).val = k := by simp [i]
    have hwi : 1 < w i := by rw [hw,hi]; exact one_lt_pow₀ hb hk0
    have hi' : e' i ≠ 0 := by
      intro he
      simp [hweights i,he] at hwi
    have hpb' : ¬ p ∣ b' := by
      intro hh
      have H : p ∣ (b')^e' i := hh.trans (dvd_pow_self _ hi')
      rw [←hweights i,hw] at H
      exact hpb (hp.dvd_of_dvd_pow H)
    simpa only [hcard] using hout p hp hpb'
  · rintro ⟨hbase,hout⟩
    exact prescribed_constant_sufficiency hz hd hb hc e w hw hbase hout

#print axioms prescribed_constant_iff
end KiwiLean.P3a
