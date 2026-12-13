import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Weighted enumeration of distinct increasing prime pairs for P11a. -/

namespace KiwiLean.P11a
open Finset
open scoped BigOperators

/-- Each pair of distinct members occurs exactly once, in increasing order. -/
def increasingPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  S.offDiag.filter (fun p => p.1 < p.2)

theorem mem_increasingPairs {S : Finset ℕ} {a b : ℕ} :
    (a,b) ∈ increasingPairs S ↔ a ∈ S ∧ b ∈ S ∧ a < b := by
  simp only [increasingPairs, mem_filter, mem_offDiag]
  exact ⟨fun ⟨⟨ha,hb,_⟩,h⟩ => ⟨ha,hb,h⟩,
    fun ⟨ha,hb,h⟩ => ⟨⟨ha,hb,ne_of_lt h⟩,h⟩⟩

noncomputable def pairMass (S : Finset ℕ) : ℝ :=
  ∑ p ∈ increasingPairs S, (1 : ℝ)/p.1 * (1/p.2)

theorem two_mul_pairMass (S : Finset ℕ) :
    2 * pairMass S = (∑ p ∈ S, (1 : ℝ)/p)^2 - ∑ p ∈ S, ((1 : ℝ)/p)^2 := by
  let f : ℕ → ℝ := fun p => 1 / p
  let g : ℕ × ℕ → ℝ := fun p => f p.1 * f p.2
  let e : (ℕ × ℕ) ↪ (ℕ × ℕ) := (Equiv.prodComm ℕ ℕ).toEmbedding
  have he : (increasingPairs S).map e =
      S.offDiag.filter (fun p => ¬ p.1 < p.2) := by
    ext ⟨p,q⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hab,heq⟩ := mem_map.mp h
      change (b,a) = (p,q) at heq
      cases heq
      obtain ⟨ha,hb,hab'⟩ := mem_increasingPairs.mp hab
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hb,ha,by omega⟩,by omega⟩
    · intro h
      obtain ⟨hh,hqp⟩ := mem_filter.mp h
      obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hh
      exact mem_map.mpr ⟨(q,p), mem_increasingPairs.mpr ⟨hq,hp,by omega⟩,rfl⟩
  have h₁ : ∑ p ∈ S.offDiag, g p = 2 * pairMass S := by
    rw [← sum_filter_add_sum_filter_not S.offDiag (fun p => p.1 < p.2) g]
    change (∑ p ∈ increasingPairs S, g p) +
      (∑ p ∈ (S.offDiag.filter (fun p => ¬ p.1 < p.2)), g p) = _
    rw [← he, sum_map]
    have h : (∑ p ∈ increasingPairs S, g (e p)) = ∑ p ∈ increasingPairs S, g p := by
      apply sum_congr rfl
      intro p _
      exact mul_comm _ _
    rw [h]
    change pairMass S + pairMass S = _
    ring
  have h₂ : (∑ p ∈ S, f p)^2 =
      (∑ p ∈ S, f p^2) + (∑ p ∈ S.offDiag, g p) := by
    calc
      _ = ∑ p ∈ S ×ˢ S, g p := by
        rw [sum_product, pow_two, sum_mul_sum]
      _ = _ := by
        rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag S), diag, sum_map]
        simp [g, Function.diag, pow_two]
  change 2 * pairMass S = (∑ p ∈ S, f p)^2 - ∑ p ∈ S, f p^2
  linarith

/-- If no reciprocal exceeds half the total lower bound, removing the
diagonal still leaves at least one quarter of the square of that bound. -/
theorem pairMass_ge {S : Finset ℕ} {A : ℝ}
    (hA : 0 ≤ A) (hs : A ≤ ∑ p ∈ S, (1 : ℝ)/p)
    (hcap : ∀ p ∈ S, (1 : ℝ)/p ≤ A/2) :
    A^2/4 ≤ pairMass S := by
  let M := ∑ p ∈ S, (1 : ℝ)/p
  have hd : (∑ p ∈ S, ((1 : ℝ)/p)^2) ≤ A/2 * M := by
    dsimp only [M]
    rw [mul_sum]
    exact sum_le_sum fun p hp => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hcap p hp) (by positivity)
  have he := two_mul_pairMass S
  change 2 * pairMass S = M^2 - _ at he
  have hm : A ≤ M := hs
  have h₁ := mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ M + A/2 by linarith)
  nlinarith only [he, hd, h₁]

#print axioms pairMass_ge
end KiwiLean.P11a
