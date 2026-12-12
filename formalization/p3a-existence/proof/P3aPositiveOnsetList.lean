import P3aOnsetList

namespace KiwiLean.P3a
open scoped BigOperators

/-- At the least onset, the entire collection of positive minimizing sets
is the finite accepted list at the least normalized bound, shifted by one. -/
theorem positiveMinimizers_decoded {d : ℕ} (hd : 1<d) (w : Fin d → ℕ)
    (hw : ∀ i, 0<w i) (i₀ : Fin d) (h₀ : w i₀=1) (hother : ∀ i ≠ i₀, 1<w i)
    (c : ℕ) (hc : 0<c) (h : Achieves w c) (A : Set ℕ) :
    let N := leastNormalizedOnset hd w hw i₀ h₀ hother c hc h
    ((∀ a∈A,0<a) ∧ ∀ n≥N+(∑ i,w i),repCount w A n=c) ↔
      ∃ f ∈ acceptedOnsetPrefixes hd w hw i₀ h₀ hother N c hc,
        A = {n | decodePositiveOnsetMember w i₀ (onsetPrefixCode d N f.val) n=true} := by
  classical
  let N := leastNormalizedOnset hd w hw i₀ h₀ hother c hc h
  let W := ∑ i,w i
  have hW : 0<W := Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i₀,Finset.mem_univ _,hw i₀⟩
  change ((∀ a∈A,0<a) ∧ ∀ n≥N+W,repCount w A n=c) ↔ _
  constructor
  · rintro ⟨ha,hcA⟩
    have hex := (infinite_of_eventual_positive hc hcA).nonempty
    let a := Nat.find hex
    have haA : a∈A := Nat.find_spec hex
    let C : Set ℕ := {x | x+a∈A}
    have hC : 0∈C := by simpa [C] using haA
    have hAC : (fun x : ℕ => x+a) '' C = A := by
      ext t
      constructor
      · rintro ⟨x,hx,rfl⟩; exact hx
      · intro ht
        have hle : a≤t := Nat.find_min' hex ht
        exact ⟨t-a,by simpa [C,Nat.sub_add_cancel hle] using ht,Nat.sub_add_cancel hle⟩
    rw [←hAC] at hcA
    obtain ⟨hN,hS⟩ := (translated_onset_iff w C a (N+W) c hc).mp hcA
    change a*W≤N+W at hN
    change ∀ n≥N+W-a*W,repCount w C n=c at hS
    have hlow : N≤N+W-a*W :=
      (leastNormalizedOnset_correct hd w hw i₀ h₀ hother c hc h _).mp ⟨C,hC,hS⟩
    have h1 : a=1 := by
      have hp := ha a haA
      by_contra hn
      have hmul := Nat.mul_le_mul_right W (show 2≤a by omega)
      omega
    rw [h1,one_mul,Nat.add_sub_cancel] at hS
    rw [h1] at hAC
    have hCN : ∀ n≥N,repCount w C n=c := hS
    obtain ⟨f,hf,he⟩ := (acceptedDecodes_iff hd w hw i₀ h₀ hother N c hc C).mp ⟨hC,hCN⟩
    refine ⟨f,hf,?_⟩
    rw [←hAC,he]
    ext n
    exact (decodePositiveOnsetMember_spec w i₀ (onsetPrefixCode d N f.val) n).symm
  · rintro ⟨f,hf,rfl⟩
    let C := decodeOnsetSet w i₀ (onsetPrefixCode d N f.val)
    obtain ⟨_,hCN⟩ := (acceptedDecodes_iff hd w hw i₀ h₀ hother N c hc C).mpr ⟨f,hf,rfl⟩
    have he : {n | decodePositiveOnsetMember w i₀ (onsetPrefixCode d N f.val) n=true} =
        (fun x : ℕ => x+1) '' C := by
      ext n
      exact decodePositiveOnsetMember_spec w i₀ (onsetPrefixCode d N f.val) n
    rw [he]
    constructor
    · rintro _ ⟨x,_,rfl⟩; exact Nat.succ_pos _
    · apply (translated_onset_iff w C 1 (N+W) c hc).mpr
      exact ⟨by change 1*W≤N+W; omega,by simpa [W] using hCN⟩

#print axioms positiveMinimizers_decoded
end KiwiLean.P3a
