module

public import KiwiLean.P16a.RandomCount
public import KiwiLean.P16a.Choose

/-! Sparse uniform hypergraphs for the two lower-bound constructions. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

/-- Under the numerical sparsity condition, there is an injective family
of m edges such that no set of at most L vertices supports more edges
than vertices. -/
theorem exists_sparse {P : Finset ℕ} {m r L : ℕ} (hr : 3 ≤ r) (hrP : r ≤ P.card)
    (hm : m ≤ P.card.choose r) (hsize : 32 * m * L^(r-2) ≤ P.card^(r-1)) :
    ∃ A : Fin m → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ P) ∧ (∀ i, (A i).card = r) ∧
      ∀ S ⊆ P, S.card ≤ L → (univ.filter fun i => A i ⊆ S).card ≤ S.card :=
  exists_sparse_of_sum (by omega) hrP hm (sparse_sum hr hrP hsize)

/-- For L at least r, a single sufficient inequality also guarantees that
the pool contains enough distinct edges for sampling without replacement. -/
theorem exists_sparse_of_size {P : Finset ℕ} {m r L : ℕ} (hr : 3 ≤ r) (hrP : r ≤ P.card)
    (hrL : r ≤ L) (hsize : 4^r * m * L^(r-2) ≤ P.card^(r-1)) :
    ∃ A : Fin m → Finset ℕ, Function.Injective A ∧ (∀ i, A i ⊆ P) ∧ (∀ i, (A i).card = r) ∧
      ∀ S ⊆ P, S.card ≤ L → (univ.filter fun i => A i ⊆ S).card ≤ S.card := by
  have hr₀ : 0 < r := by omega
  have h₁ : r^2 ≤ 4^r := by
    refine (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r)).le 2).trans_eq ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    rfl
  have h₂ : r^r ≤ 4^r * L^(r-2) := by
    conv_lhs => rw [show r^r = r^2 * r^(r-2) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hrL _)
  have h₃ : P.card^r ≤ P.card.choose r * r^r := by
    simpa using Random.choose_cross hrP r
  have hm : m ≤ P.card.choose r := by
    apply (Nat.mul_le_mul_right_iff (pow_pos hr₀ r)).mp
    calc
      _ ≤ m * (4^r * L^(r-2)) := Nat.mul_le_mul_left m h₂
      _ = 4^r * m * L^(r-2) := by ring
      _ ≤ P.card^(r-1) := hsize
      _ ≤ P.card^r := Nat.pow_le_pow_right (hr₀.trans_le hrP) (by omega)
      _ ≤ _ := h₃
  have h₄ : 32 ≤ 4^r := le_trans (by decide : 32 ≤ 4^3) (Nat.pow_le_pow_right (by decide) hr)
  exact exists_sparse hr hrP hm ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₄)).trans hsize)

end KiwiLean.P16a
