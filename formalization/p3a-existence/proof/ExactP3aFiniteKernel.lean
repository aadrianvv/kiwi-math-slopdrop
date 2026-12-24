import ExactP3aPolynomialMahler

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem finite_reachable_mahler_states (β : ℕ) (hβ : 1<β)
    (G : (ℤ⟦X⟧)ˣ) (K A : ℤ[X])
    (hG : (G:ℤ⟦X⟧)=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) (G:ℤ⟦X⟧))
    (hA : BooleanSeries ((A:ℤ⟦X⟧)*(G:ℤ⟦X⟧))) :
    ({P | MahlerReachable β K A P} : Set ℤ[X]).Finite := by
  classical
  let D := max A.natDegree K.natDegree
  have hK : K.natDegree ≤ (β-1)*D := by
    have H : 1≤β-1 := by omega
    have HH : D≤(β-1)*D := by simpa only [one_mul] using Nat.mul_le_mul_right D H
    exact (le_max_right A.natDegree K.natDegree).trans HH
  have HB (P : ℤ[X]) (hP : MahlerReachable β K A P) :
      P.natDegree≤D ∧ BooleanThrough D ((P:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) :=
    ⟨reachable_polynomial_degrees β D (Nat.zero_lt_one.trans hβ) K A hK (le_max_left _ _) P hP,
      (mahler_boolean_iff_reachable_prefix β D hβ (G:ℤ⟦X⟧) K A hG).mp hA P hP⟩
  let _ := finite_boolean_polynomial_states D G
  let f (P : {P : ℤ[X] // MahlerReachable β K A P}) :
      {P : ℤ[X] // P.natDegree≤D ∧ BooleanThrough D ((P:ℤ⟦X⟧)*(G:ℤ⟦X⟧))} :=
    ⟨P.val,HB P.val P.property⟩
  exact Set.finite_coe_iff.mp
    (Finite.of_injective f (fun P Q h => by
      apply Subtype.ext
      change (f P).val=(f Q).val
      rw [h]))

/-- The β-kernel of the actual representing set is contained in a finite
set closed under all digit extractions. -/
theorem normalized_counts_have_finite_digit_kernel {ι : Type*} [Fintype ι]
    (hd : 1<Fintype.card ι) (w : ι→ℕ) (hw : ∀ i,0<w i)
    (A : Set ℕ) (hA : 0∈A) (N c : ℕ) (hc : 0<c)
    (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (b m β : ℕ) (S : Set ℤ⟦X⟧),
      1<b ∧ 0<m ∧ 1<β ∧ β=b^m ∧ S.Finite ∧ characteristicSeries A∈S ∧
      ∀ F∈S,∀ j<β,digitSection β j F∈S := by
  obtain ⟨b,m,β,hβ,k,M,K,G,hb,hm,he,_,_,_,_,hF,hG⟩ :=
    normalized_counts_have_polynomial_mahler_form hd w hw A hA N c hc hcount
  have hB : BooleanSeries ((M:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) := by
    rw [←hF]
    intro n
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split <;> simp
  let S := (fun P : ℤ[X] => (P:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) '' {P | MahlerReachable β K M P}
  refine ⟨b,m,β,S,hb,hm,hβ,he,(finite_reachable_mahler_states _ hβ G K M hG hB).image _,?_,?_⟩
  · exact ⟨M,MahlerReachable.start,hF.symm⟩
  · intro F hF j hj
    obtain ⟨P,hP,rfl⟩ := hF
    rw [mahler_state_step_identity β (Nat.zero_lt_one.trans hβ) (G:ℤ⟦X⟧) K P hG j hj]
    exact ⟨_,MahlerReachable.step hP j hj,rfl⟩

#print axioms normalized_counts_have_finite_digit_kernel
end KiwiLean.P3a
