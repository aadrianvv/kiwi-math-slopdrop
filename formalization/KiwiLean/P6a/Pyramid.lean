module

public import KiwiLean.P6a.Grid
public import Mathlib.Data.Finset.Sigma

/-! Discrete pyramids in the clique grid. An extra unit in each coordinate
away from the base vertex makes the normalized minimum strict. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

namespace Pyramid

variable {V : Type} [DecidableEq V] {x : V → ℝ}

private abbrev Input (V : Type) := Σ i : V, Σ _ : ℕ, ({j : V // j ≠ i} → ℕ)

private def extend (i : V) (w : {j : V // j ≠ i} → ℕ) (j : V) :=
  if h : j ≠ i then w ⟨j,h⟩ else 0

private def point (x : V → ℝ) (i : V) (t : ℕ) (w : {j : V // j ≠ i} → ℕ) (j : V) :=
  if j = i then t else extend i w j + ⌊(t:ℝ) / x i * x j⌋₊ + 1

private def encode (x : V → ℝ) (v : Input V) :=
  point x v.1 v.2.1 v.2.2

private lemma strict_min (hx : ∀ i, 0 < x i) (i : V) (t : ℕ)
    (w : {j : V // j ≠ i} → ℕ) (j : V) (hj : j ≠ i) :
    (point x i t w i : ℝ) / x i < (point x i t w j : ℝ) / x j := by
  simp only [point, hj, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  rw [lt_div_iff₀ (hx j)]
  linarith only [Nat.lt_floor_add_one ((t:ℝ) / x i * x j),
    Nat.cast_nonneg (α := ℝ) (extend i w j)]

private lemma injective (hx : ∀ i, 0 < x i) : Function.Injective (encode x) := by
  rintro ⟨i,t,w⟩ ⟨j,u,v⟩ h
  change point x i t w = point x j u v at h
  have he : i = j := by
    by_contra hij
    have h₁ := strict_min hx i t w j (Ne.symm hij)
    rw [h] at h₁
    exact h₁.not_ge (strict_min hx j u v i hij).le
  subst j
  have ht : t = u := by simpa [point] using congrFun h i
  subst u
  have hw : w = v := by
    funext a
    simpa [point, extend, a.property] using congrFun h a.val
  subst v
  rfl

variable [Fintype V] {G : SimpleGraph V}

omit [DecidableEq V] [Fintype V] in
private lemma floor_sum (hx : ∀ i, 0 < x i) (hf : Feasible G x) (i : V) (t : ℕ)
    {S : Finset V} (hs : G.IsClique (S : Set V)) :
    ∑ j ∈ S, ⌊(t:ℝ) / x i * x j⌋₊ ≤ ⌊(t:ℝ) / x i⌋₊ := by
  have hu := div_nonneg (Nat.cast_nonneg (α := ℝ) t) (hx i).le
  apply Nat.le_floor
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ j ∈ S, (t:ℝ) / x i * x j :=
      sum_le_sum fun j _ => Nat.floor_le (mul_nonneg hu (hx j).le)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right hu (hf S hs)

omit [Fintype V] in
private lemma extended_sum (i : V) (w : {j : V // j ≠ i} → ℕ) (S : Finset V) :
    ∑ j ∈ S, extend i w j = ∑ j ∈ S.subtype (· ≠ i), w j := by
  have h : ∑ j ∈ S.subtype (· ≠ i), extend i w j.val = ∑ j ∈ S.subtype (· ≠ i), w j :=
    sum_congr rfl fun j _ => by simp [extend, j.property]
  rw [← h, sum_subtype_eq_sum_filter, sum_filter]
  exact sum_congr rfl fun j _ => by by_cases hj : j ≠ i <;> simp [extend, hj]

omit [Fintype V] in
private lemma induced_clique (i : V) {S : Finset V} (hs : G.IsClique (S : Set V)) :
    (dropVertex G i).IsClique ((S.subtype (· ≠ i)) : Set {j : V // j ≠ i}) := by
  apply SimpleGraph.isClique_induce_iff.mpr
  intro j hj l hl hjl
  obtain ⟨a, ha, rfl⟩ := hj
  obtain ⟨b, hb, rfl⟩ := hl
  exact hs (mem_subtype.mp ha) (mem_subtype.mp hb) hjl

private lemma point_mem (hx : ∀ i, 0 < x i) (hf : Feasible G x) (k L : ℕ)
    (i : V) (t : ℕ) (w : {j : V // j ≠ i} → ℕ)
    (ht : t ∈ range (⌊(k:ℝ) * x i⌋₊+1))
    (hw : w ∈ grid (dropVertex G i) (k - ⌊(t:ℝ)/x i⌋₊ + L)) :
    point x i t w ∈ grid G (k + L + Fintype.card V) := by
  have ht' : ⌊(t:ℝ)/x i⌋₊ ≤ k := by
    refine Nat.floor_le_of_le ((div_le_iff₀ (hx i)).mpr ?_)
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp ht))).trans
      (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx i).le))
  apply mem_grid.mpr
  intro S hs
  have h₁ : ∑ j ∈ S, extend i w j ≤ k - ⌊(t:ℝ)/x i⌋₊ + L := by
    rw [extended_sum]
    exact mem_grid.mp hw _ (induced_clique i hs)
  have h₂ := floor_sum hx hf i t hs
  have h₃ (j : V) : point x i t w j ≤ extend i w j + ⌊(t:ℝ) / x i * x j⌋₊ + 1 := by
    by_cases hj : j = i
    · subst j
      simp [point, extend, div_mul_cancel₀ _ (hx i).ne']
    exact le_of_eq (by simp [point, hj])
  refine (sum_le_sum (fun j _ => h₃ j)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have := card_le_univ S
  omega

end Pyramid
open Pyramid

/-- Count all layers of the discrete pyramids by encoding the distinguished
vertex, the layer number, and the remaining grid point. -/
theorem pyramid {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ i, 0 < x i) (hf : Feasible G x) (k L : ℕ) :
    (∑ i, ∑ t ∈ range (⌊(k:ℝ)*x i⌋₊+1),
      (grid (dropVertex G i) (k - ⌊(t:ℝ)/x i⌋₊ + L)).card) ≤
      (grid G (k+L+Fintype.card V)).card := by
  let T : Finset (Input V) := univ.sigma fun i =>
    (range (⌊(k:ℝ)*x i⌋₊+1)).sigma fun t =>
      grid (dropVertex G i) (k - ⌊(t:ℝ)/x i⌋₊ + L)
  suffices T.card ≤ (grid G (k+L+Fintype.card V)).card by
    simpa only [T, card_sigma] using this
  refine card_le_card_of_injOn (encode x) ?_ (injective hx).injOn
  rintro ⟨i,t,w⟩ h
  obtain ⟨ht,hw⟩ := mem_sigma.mp (mem_sigma.mp h).2
  exact point_mem hx hf k L i t w ht hw

end
end KiwiLean.P6a
