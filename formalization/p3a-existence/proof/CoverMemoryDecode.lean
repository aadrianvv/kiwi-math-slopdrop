import CoverMemorySoundWitness

namespace KiwiLean.P3a
open Finset
open scoped BigOperators Classical

/-- An accepting finite path and nonempty cycle unfold to an infinite
walk which eventually uses only cycle edges. -/
theorem reachable_cycle_walk {α : Type*} {R Z : α → α → Prop} (hZR : Z ≤ R)
    {s t : α} (hp : Relation.ReflTransGen R s t) (hcycle : Relation.TransGen Z t t) :
    ∃ (f : ℕ → α) (N : ℕ), f 0 = s ∧ (∀ j, R (f j) (f (j+1))) ∧
      (∀ j ≥ N, Z (f j) (f (j+1))) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    let C := {x : α // Relation.TransGen Z x x}
    have hh (x : C) : ∃ y : C, Z x.val y.val := by
      obtain ⟨y,hxy,hyx⟩ := Relation.TransGen.head'_iff.mp x.property
      exact ⟨⟨y,Relation.TransGen.tail' hyx hxy⟩,hxy⟩
    choose next hnext using hh
    let orbit : ℕ → C := Nat.rec ⟨t,hcycle⟩ (fun _ x => next x)
    refine ⟨fun j => (orbit j).val,0,rfl,?_,?_⟩
    · exact fun j => hZR _ _ (hnext (orbit j))
    · exact fun j _ => hnext (orbit j)
  | @head a c h₁ _ ih =>
    obtain ⟨f,N,hf,hR,hZ⟩ := ih
    let g : ℕ → α
      | 0 => a
      | j+1 => f j
    refine ⟨g,N+1,rfl,?_,?_⟩
    · intro j
      cases j with
      | zero => simpa [g,hf] using h₁
      | succ j => exact hR j
    · intro j hj
      cases j with
      | zero => omega
      | succ j => exact hZ j (by omega)

/-- Decoding any accepted graph walk yields an actual cover of exactly
the prescribed excess. In particular, the executable test is complete. -/
theorem isCoverExcess_of_coverCostTest {B : Finset ℕ} {E : ℕ}
    (h : coverCostTest B E = true) : IsCoverExcess B E := by
  obtain ⟨t,ht,hcycle⟩ := (coverCostTest_iff_machine B E).mp h
  obtain ⟨s,N,hs,hR,hZ⟩ := reachable_cycle_walk (fun _ _ h => h.1) ht hcycle
  choose bit hpos hmem hcost using hR
  let T : Set ℕ := {j | bit j = true}
  have hm (j : ℕ) : (s j).1 = coverMemoryAt (B.sup id) bit j := by
    induction j with
    | zero => rw [hs,coverMemoryAt_zero]; rfl
    | succ j ih => rw [hmem j,ih,coverMemoryAt_succ]
  have hEq (j : ℕ) : coverMemoryMass B (s j).1 (bit j) = Nat.card (NatCoverRep B T j) := by
    rw [hm,coverMemoryMass_eq_coverMass]
    have he : (fun j => (bit j).toNat) = coverIndicator T := by
      funext j
      cases hbit : bit j <;> simp [coverIndicator,T,hbit]
    rw [he,coverMass_indicator_eq_card]
  have htot (j : ℕ) : (s j).2.val = ∑ i ∈ Finset.range j, (Nat.card (NatCoverRep B T i) - 1) := by
    induction j with
    | zero => rw [hs]; simp [coverCostInitial]
    | succ j ih => rw [hcost j,ih,hEq,Finset.sum_range_succ]
  have hu (j : ℕ) (hj : N ≤ j) : Nat.card (NatCoverRep B T j) = 1 := by
    obtain ⟨_,h₁,h₂⟩ := hZ j hj
    have H := hcost j
    rw [h₁,h₂,hEq j] at H
    have Hpos := hpos j
    rw [hEq j] at Hpos
    omega
  refine ⟨T,N,?_,fun j hj => (Nat.card_eq_one_iff_unique.mp (hu j hj)).1,?_⟩
  · intro j
    have Hpos := hpos j
    rw [hEq j] at Hpos
    by_contra hn
    let := not_nonempty_iff.mp hn
    simp at Hpos
  · rw [←htot]
    exact (hZ N le_rfl).2.1.symm

theorem coverCostTest_iff (B : Finset ℕ) (E : ℕ) :
    coverCostTest B E = true ↔ IsCoverExcess B E :=
  ⟨isCoverExcess_of_coverCostTest, coverCostTest_of_isCoverExcess⟩

#print axioms coverCostTest_iff
end KiwiLean.P3a
