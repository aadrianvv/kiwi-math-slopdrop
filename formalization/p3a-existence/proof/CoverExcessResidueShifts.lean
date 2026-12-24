import CoverMemoryDecode

namespace KiwiLean.P3a
open Finset
open scoped BigOperators Classical

theorem coverMass_shift (B : Finset ℕ) (g : ℕ → ℕ) (r t : ℕ) :
    coverMass B (fun j => if r ≤ j then g (j-r) else 0) t =
      if r ≤ t then coverMass B g (t-r) else 0 := by
  by_cases h : r ≤ t
  · rw [ite_eq_left h]
    unfold coverMass
    apply Finset.sum_congr rfl
    intro k _
    by_cases hkt : k ≤ t-r
    · have h₁ : k ≤ t := by omega
      have h₂ : r ≤ t-k := by omega
      simp only [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left hkt,show t-k-r=t-r-k by omega]
    · by_cases hk : k ≤ t
      · have hh : ¬r ≤ t-k := by omega
        simp [hk,hh,hkt]
      · simp [hk,hkt]
  · rw [ite_eq_right h]
    unfold coverMass
    apply Finset.sum_eq_zero
    intro k _
    have hh : ¬r ≤ t-k := by omega
    simp [hh]

theorem sum_range_shift_zero (g : ℕ → ℕ) (r M : ℕ) (h : r ≤ M) :
    (∑ j ∈ Finset.range M, if r ≤ j then g (j-r) else 0) =
      ∑ j ∈ Finset.range (M-r), g j := by
  conv_lhs => rw [←Nat.add_sub_of_le h,Finset.sum_range_add]
  have hz : (∑ j ∈ Finset.range r, if r ≤ j then g (j-r) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [show ¬r ≤ j by have := Finset.mem_range.mp hj; omega]
  simp [hz]

theorem sum_excess_add_length (c : ℕ → ℕ) (M : ℕ) (hc : ∀ j, 0 < c j) :
    (∑ j ∈ Finset.range M, (c j - 1)) + M = ∑ j ∈ Finset.range M, c j := by
  calc
    _ = (∑ j ∈ Finset.range M, (c j - 1)) + ∑ _j ∈ Finset.range M, (1:ℕ) := by simp
    _ = _ := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hc j)

/-- Shifting a cover by r and filling the first r positions increases its
excess by exactly r times one less than the number of exponents. -/
theorem isCoverExcess_add_residue_shift (B : Finset ℕ) (hz : 0 ∈ B) {E : ℕ}
    (h : IsCoverExcess B E) (r : ℕ) :
    IsCoverExcess B (E + (B.card-1)*r) := by
  obtain ⟨T,N,hp,hu,hE⟩ := h
  let T' : Set ℕ := {j | j < r ∨ j-r ∈ T}
  let g (j : ℕ) : ℕ := if r ≤ j then coverIndicator T (j-r) else 0
  let f (j : ℕ) : ℕ := if j < r then 1 else 0
  let c (j : ℕ) := Nat.card (NatCoverRep B T j)
  let c' (j : ℕ) := Nat.card (NatCoverRep B T' j)
  let M := max (N+r) (r+B.sup id)
  have hind : coverIndicator T' = (fun j => g j + f j) := by
    funext j
    by_cases hj : j < r
    · simp [coverIndicator,T',g,f,hj,show ¬r ≤ j by omega]
    · simp [coverIndicator,T',g,f,hj,show r ≤ j by omega]
  have hmass (j : ℕ) : c' j = (if r ≤ j then c (j-r) else 0) + coverMass B f j := by
    change Nat.card (NatCoverRep B T' j) = _
    rw [←coverMass_indicator_eq_card,hind,coverMass_add,show g = _ from rfl,coverMass_shift]
    simp only [c,coverMass_indicator_eq_card]
  have hpos (j : ℕ) : 0 < c j := by
    let := hp j
    let := natCoverRep_finite_of_finset B T j
    exact Nat.card_pos
  have hpos' (j : ℕ) : 0 < c' j := by
    rw [hmass]
    by_cases hj : r ≤ j
    · rw [ite_eq_left hj]
      exact (hpos _).trans_le (Nat.le_add_right _ _)
    · rw [ite_eq_right hj,zero_add]
      have H := Finset.single_le_sum (f := fun k : ℕ => if k ≤ j then f (j-k) else 0)
        (fun _ _ => Nat.zero_le _) hz
      have H' : 1 ≤ coverMass B f j := by simpa [f,show j < r by omega,coverMass] using H
      exact H'
  have hone (j : ℕ) (hj : N ≤ j) : c j = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hu j hj,hp j⟩
  have hMnr : N+r ≤ M := le_max_left _ _
  have hMri (i : ℕ) (hi : i ∈ B) : r+i ≤ M :=
    (Nat.add_le_add_left (Finset.le_sup (f := id) hi) _).trans (le_max_right _ _)
  have hM (j : ℕ) (hj : M ≤ j) : c' j = 1 := by
    rw [hmass,ite_eq_left (show r ≤ j by omega),hone _ (by omega)]
    have hz' : coverMass B f j = 0 := by
      unfold coverMass
      apply Finset.sum_eq_zero
      intro i hi
      have hd := hMri i hi
      have hd' : ¬ j-i < r := by omega
      simp [f,hd']
    simp [hz']
  have hold : (∑ j ∈ Finset.range (M-r), (c j - 1)) = E := by
    have H : N ≤ M-r := by omega
    conv_lhs => rw [←Nat.add_sub_of_le H,Finset.sum_range_add]
    have H0 : (∑ j ∈ Finset.range (M-r-N), (c (N+j)-1))=0 :=
      Finset.sum_eq_zero fun j _ => by simp only [hone _ (Nat.le_add_right _ _),Nat.sub_self]
    rw [H0,add_zero,hE]
  have hadd := sum_excess_add_length c (M-r) hpos
  rw [hold] at hadd
  have hsum : (∑ j ∈ Finset.range M, c' j) = E+(M-r)+B.card*r := by
    simp_rw [hmass,Finset.sum_add_distrib]
    rw [sum_range_shift_zero c r M (by omega),←hadd,prefix_coverMass B f r M
      (fun j hj => by simp [f,show ¬ j < r by omega]) hMri]
    have Hf : (∑ j ∈ Finset.range r, f j) = r := by
      calc
        _ = ∑ _j ∈ Finset.range r, (1:ℕ) := Finset.sum_congr rfl fun j hj => by
          simp [f,Finset.mem_range.mp hj]
        _ = _ := by simp
    rw [Hf]
  have H := sum_excess_add_length c' M hpos'
  rw [hsum] at H
  have hcard : 1 ≤ B.card := Finset.Nonempty.card_pos ⟨0,hz⟩
  have hc' : B.card*r = (B.card-1)*r+r := by
    have H : B.card-1+1=B.card := Nat.sub_add_cancel hcard
    calc
      _ = (B.card-1+1)*r := congrArg (·*r) H.symm
      _ = _ := by ring
  rw [hc'] at H
  refine ⟨T',M,?_,fun j hj => (Nat.card_eq_one_iff_unique.mp (hM j hj)).1,?_⟩
  · intro j
    by_contra hn
    let := not_nonempty_iff.mp hn
    have hp' := hpos' j
    simp [c'] at hp'
  · change E + (B.card-1)*r = ∑ j ∈ Finset.range M, (c' j - 1)
    omega

#print axioms isCoverExcess_add_residue_shift
end KiwiLean.P3a
