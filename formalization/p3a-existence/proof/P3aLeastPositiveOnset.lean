import P3aLeastOnsetDecision

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- The first positive onset is the first normalized onset plus the sum
of the weights. This bound is both necessary and achievable. -/
theorem leastPositiveOnset_correct {d : ℕ} (hd : 1<d) (w : Fin d → ℕ) (hw : ∀ i, 0<w i)
    (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (c : ℕ) (hc : 0<c) (h : Achieves w c) (N : ℕ) :
    (∃ A : Set ℕ, A.Infinite ∧ (∀ x∈A, 0<x) ∧ ∀ n ≥ N, repCount w A n=c) ↔
      leastNormalizedOnset hd w hw i₀ h₀ hother c hc h + ∑ i,w i ≤ N := by
  let L := leastNormalizedOnset hd w hw i₀ h₀ hother c hc h
  let W := ∑ i,w i
  change _ ↔ L+W≤N
  constructor
  · rintro ⟨A,hAi,hAp,hcN⟩
    have hex : ∃ a : ℕ,a∈A := hAi.nonempty
    let a := Nat.find hex
    have ha : a∈A := Nat.find_spec hex
    let B : Set ℕ := {x | x+a∈A}
    have hB : 0∈B := by simpa [B] using ha
    have hAB : (fun x : ℕ => x+a) '' B = A := by
      ext t
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx
      · intro ht
        have hle : a≤t := Nat.find_min' hex ht
        exact ⟨t-a,by simpa [B,Nat.sub_add_cancel hle] using ht,Nat.sub_add_cancel hle⟩
    rw [←hAB] at hcN
    obtain ⟨haN,hcount⟩ := (translated_onset_iff w B a N c hc).mp hcN
    have hL : L ≤ N-a*W :=
      (leastNormalizedOnset_correct hd w hw i₀ h₀ hother c hc h _).mp ⟨B,hB,hcount⟩
    have hposA := hAp a ha
    have hW : W ≤ a*W := by
      have hh := Nat.mul_le_mul_right W (show 1≤a by omega)
      simpa only [one_mul] using hh
    change a*W ≤ N at haN
    omega
  · intro hn
    obtain ⟨B,_,hB⟩ :=
      (leastNormalizedOnset_correct hd w hw i₀ h₀ hother c hc h (N-W)).mpr (by omega)
    let A : Set ℕ := (fun x : ℕ => x+1) '' B
    have hcount : ∀ n ≥ N, repCount w A n=c := by
      apply (translated_onset_iff w B 1 N c hc).mpr
      simpa only [one_mul,W] using And.intro (show W≤N by omega) hB
    refine ⟨A,infinite_of_eventual_positive hc hcount,?_,hcount⟩
    rintro _ ⟨x,_,rfl⟩
    exact Nat.succ_pos x

/-- The normalized sets achieving the least onset are exactly the sets
represented by the accepting bounded numerators at that onset. -/
theorem normalized_minimizers_numerator_iff {d : ℕ} (hd : 1<d) (w : Fin d → ℕ)
    (hw : ∀ i, 0<w i) (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (c : ℕ) (hc : 0<c) (h : Achieves w c) (A : Set ℕ) (hA : 0∈A) :
    (∀ n ≥ leastNormalizedOnset hd w hw i₀ h₀ hother c hc h, repCount w A n=c) ↔
      ∃ f : ↥(normalizedOnsetPrefixes d (leastNormalizedOnset hd w hw i₀ h₀ hother c hc h) c),
        (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
          ((onsetPrefixCode d (leastNormalizedOnset hd w hw i₀ h₀ hother c hc h) f.val).poly:ℤ⟦X⟧) := by
  let N := leastNormalizedOnset hd w hw i₀ h₀ hother c hc h
  constructor
  · intro hcA
    obtain ⟨f,hf0,hfN,hAQ⟩ :=
      actual_onset_mem_candidate_code_of_card d (Fintype.card_fin d) w hw A hA N c hcA
    exact ⟨⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf0,hfN⟩⟩,hAQ⟩
  · rintro ⟨f,hAQ⟩
    exact (actual_numerator_degree_iff w hw A N c _ (normalizedOnsetPrefixes_spec f.property).2 hAQ).mp
      (onsetPrefixCode_degree_le _ _ _)

#print axioms leastPositiveOnset_correct
#print axioms normalized_minimizers_numerator_iff
end KiwiLean.P3a
