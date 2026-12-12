module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.P1a
open scoped BigOperators

/-- A nonnegative fractional matching saturating every left vertex admits
an integral matching in the same positive support. -/
theorem matching_of_fractional {L R : Type*} [Fintype L] [Fintype R]
    (w : L → R → ℝ) (hw : ∀ a b, 0≤w a b)
    (hl : ∀ a, ∑ b,w a b=1) (hr : ∀ b, ∑ a,w a b≤1) :
    ∃ f : L → R, Function.Injective f ∧ ∀ a,0<w a (f a) := by
  classical
  let t (a : L) : Finset R := Finset.univ.filter (fun b => 0<w a b)
  have hc (s : Finset L) : s.card ≤ (s.biUnion t).card := by
    let N := s.biUnion t
    have hz (a : L) (ha : a∈s) (b : R) (hb : b∉N) : w a b=0 := by
      have h := hw a b
      by_contra hn
      exact hb (Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_ne h (Ne.symm hn)⟩⟩)
    have H : (s.card:ℝ) ≤ N.card := calc
      (s.card:ℝ) = ∑ a ∈ s, ∑ b,w a b := by simp [hl]
      _ = ∑ a ∈ s, ∑ b ∈ N,w a b := by
        apply Finset.sum_congr rfl
        intro a ha
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => hz a ha b hb)
      _ = ∑ b ∈ N, ∑ a ∈ s,w a b := Finset.sum_comm
      _ ≤ ∑ _b ∈ N,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hw a b)).trans (hr b)
      _ = N.card := by simp
    exact_mod_cast H
  obtain ⟨f,hi,hs⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  exact ⟨f,hi,fun a => (Finset.mem_filter.mp (hs a)).2⟩

#print axioms matching_of_fractional
end KiwiLean.P1a
