import Mathlib

/-! Exact feasible nested neighborhoods for every prescribed degree vector,
and bounded top-up of sparse degree sums. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

/-- Fill exactly E missing edges without exceeding the number of available
leaves. Every coordinate changes by at most E. -/
theorem top_up_degrees {A : Type} [Fintype A] [DecidableEq A] (d : A → ℕ)
    (N E : ℕ) (hd : ∀ a, d a ≤ N)
    (hcap : (∑ a, d a)+E ≤ (Fintype.card A)*N) :
    ∃ d' : A → ℕ, (∑ a, d' a) = (∑ a, d a)+E ∧
      ∀ a, d a ≤ d' a ∧ d' a ≤ N ∧ d' a ≤ d a+E := by
  induction E generalizing d with
  | zero => exact ⟨d,by simp,fun a ↦ ⟨le_rfl,hd a,by simp⟩⟩
  | succ E ih =>
    have H : ∃ a, d a < N := by
      by_contra hn
      push Not at hn
      have hh (a : A) : d a = N := le_antisymm (hd a) (hn a)
      have HS : (∑ a, d a) = (Fintype.card A)*N := by simp [hh,Nat.mul_comm]
      omega
    obtain ⟨a,ha⟩ := H
    let d₁ (x : A) := d x + (if x=a then 1 else 0)
    have hsum : (∑ x, d₁ x) = (∑ x, d x)+1 := by
      simp [d₁,Finset.sum_add_distrib]
    have hd₁ (x : A) : d₁ x ≤ N := by
      by_cases hx : x=a
      · subst x
        simpa [d₁] using ha
      · simpa [d₁,hx] using hd x
    obtain ⟨d',hs,hh⟩ := ih d₁ hd₁ (by rw [hsum]; omega)
    refine ⟨d',by rw [hs,hsum]; omega,?_⟩
    intro x
    obtain ⟨h₁,h₂,h₃⟩ := hh x
    have Hx : d x ≤ d₁ x ∧ d₁ x ≤ d x+1 := by
      dsimp [d₁]
      split <;> omega
    exact ⟨Hx.1.trans h₁,h₂,by omega⟩

/-- Choose the first d leaves in a fixed ordering. This does not impose
any restrictions on the degree vector apart from the leaf capacity. -/
def canonicalNeighbors {A : Type} (N : ℕ) (d : A → ℕ) (a : A) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ j.val < d a)

theorem canonicalNeighbors_nested {A : Type} (N : ℕ) (d : A → ℕ) (a b : A) :
    canonicalNeighbors N d a ⊆ canonicalNeighbors N d b ∨
      canonicalNeighbors N d b ⊆ canonicalNeighbors N d a := by
  have H (u v : A) (hle : d u ≤ d v) :
      canonicalNeighbors N d u ⊆ canonicalNeighbors N d v := by
    intro j hj
    simp only [canonicalNeighbors,Finset.mem_filter,Finset.mem_univ,true_and] at *
    exact hj.trans_le hle
  exact (le_total (d a) (d b)).imp (H a b) (H b a)

theorem canonicalNeighbors_card {A : Type} (N : ℕ) (d : A → ℕ) (a : A) (h : d a ≤ N) :
    (canonicalNeighbors N d a).card = d a := by
  let e : Fin (d a) ↪ Fin N := Fin.castLEEmb h
  have H : canonicalNeighbors N d a = Finset.univ.map e := by
    ext j
    rw [canonicalNeighbors,Finset.mem_filter,Finset.mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val,hj.2⟩,Finset.mem_univ _,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨Finset.mem_univ _,i.isLt⟩
  rw [H,Finset.card_map,Finset.card_univ,Fintype.card_fin]

#print axioms top_up_degrees
#print axioms canonicalNeighbors_card
end
end KiwiLean.P6c
