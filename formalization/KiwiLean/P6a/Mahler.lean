module

public import KiwiLean.P6a.Dual
public import KiwiLean.P6a.GridPyramid
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Choose

/-! The grid form of the unconditional Mahler inequality. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V → ℝ} {w : Finset V → ℝ}

/-- The vertex marginals satisfy the complementary clique inequalities:
a clique and a complementary clique intersect in at most one vertex. -/
lemma TightLaw.compl_feasible (l : TightLaw G x w)
    (hy : ∀ i, y i = ∑ S : Finset V, if i ∈ S then w S else 0) : Feasible Gᶜ y := by
  intro T ht
  simp_rw [hy]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := w) ?_) l.total.le
  intro S _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  rcases (l.nonneg S).eq_or_lt with he | hp
  · rw [← he, mul_zero]
  have hs := (l.tight S hp).1
  have hc : (T ∩ S).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨hit, his⟩ := mem_inter.mp hi
    obtain ⟨hjt, hjs⟩ := mem_inter.mp hj
    by_contra hne
    exact ((G.compl_adj i j).mp (ht hit hjt hne)).2 (hs his hjs hne)
  exact mul_le_of_le_one_left hp.le (by exact_mod_cast hc)

omit [DecidableEq V] in
/-- Absorb the factorial into one side of Cauchy–Schwarz. This makes the
pointwise lower bound exactly one, avoiding any choice of square roots. -/
private lemma pyramid_product [Nonempty V] {a b : V → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hxy : ∀ i, y i * x i = 1 / (Fintype.card V : ℝ))
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hab : ∀ i, 1 ≤ ((Fintype.card V - 1).factorial : ℝ) * a i * b i) :
    1 ≤ ((Fintype.card V).factorial : ℝ) * ((∑ i, x i * a i) / Fintype.card V) *
        ((∑ i, y i * b i) / Fintype.card V) := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he : ((Fintype.card V).factorial : ℝ) =
      Fintype.card V * ((Fintype.card V - 1).factorial : ℝ) := by
    have hh := Nat.factorial_succ (Fintype.card V - 1)
    rw [Nat.sub_add_cancel Fintype.card_pos] at hh
    exact_mod_cast hh
  have hi (i : V) : (1:ℝ)^2 ≤ ((Fintype.card V).factorial : ℝ) * (x i * a i) * (y i * b i) := by
    rw [one_pow, he]
    refine (hab i).trans_eq ?_
    conv_rhs =>
      rw [show (Fintype.card V : ℝ) * ((Fintype.card V - 1).factorial : ℝ) * (x i * a i) *
        (y i * b i) = ((Fintype.card V - 1).factorial : ℝ) * a i * b i *
          ((Fintype.card V : ℝ) * (y i * x i)) by ring]
      rw [hxy, mul_one_div_cancel hn.ne', mul_one]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun _ => (1:ℝ))
    (f := fun i => ((Fintype.card V).factorial : ℝ) * (x i * a i)) (g := fun i => y i * b i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hx i).le (ha i)))
    (fun i _ => mul_nonneg (hy i).le (hb i)) (fun i _ => hi i)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_one, ← mul_sum] at h
  field_simp
  linarith only [h]

omit [Fintype V] [DecidableEq V] in
private lemma complement_drop (G : SimpleGraph V) (i : V) :
    (dropVertex G i)ᶜ = dropVertex Gᶜ i := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  rw [SimpleGraph.compl_adj, SimpleGraph.induce_adj, SimpleGraph.induce_adj, SimpleGraph.compl_adj]
  exact and_congr (not_congr Subtype.val_injective.eq_iff.symm) Iff.rfl

private lemma card_drop (i : V) :
    Fintype.card {j : V // j ≠ i} = Fintype.card V - 1 := by
  simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun j => j = i)

private lemma grid_zero_dim (G : SimpleGraph V) (hn : Fintype.card V = 0) : GridLower G 1 := by
  refine ⟨0, fun k => ?_⟩
  have he : (0 : V → ℕ) ∈ grid G (k+0) := mem_grid.mpr (by simp)
  rw [hn, pow_zero, one_mul]
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨_, he⟩)

/-- Dimension induction for the clique grid paired with a second grid.
The dual apex only needs to be a marginal vector of a tight clique law. -/
theorem mahler_of_dual
    (L : ∀ {W : Type} [Fintype W] [DecidableEq W], SimpleGraph W → ℝ → Prop)
    (hz : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W = 0 → L H 1)
    (hpyr : ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
      {H : SimpleGraph W} {u v b : W → ℝ} {μ : Finset W → ℝ},
      TightLaw H u μ → (∀ i, v i = ∑ S, if i ∈ S then μ S else 0) →
      (∀ i, 0 < v i) → (∀ i, 0 ≤ b i) → (∀ i, L (dropVertex Hᶜ i) (b i)) →
      L Hᶜ ((∑ i, v i * b i) / Fintype.card W))
    (n : ℕ) (hn : Fintype.card V = n) (G : SimpleGraph V) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ GridLower G a ∧ L Gᶜ b ∧
      1 ≤ ((Fintype.card V).factorial : ℝ) * a * b := by
  induction n generalizing V with
  | zero =>
    exact ⟨1, 1, zero_le_one, zero_le_one, grid_zero_dim G hn,
      hz Gᶜ hn, by simp [hn]⟩
  | succ n ih =>
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, y, w, l, hm, hy, hxy, _⟩ := exists_optimal_dual G
    have section_estimate (i : V) :
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ GridLower (dropVertex G i) a ∧
          L (dropVertex Gᶜ i) b ∧
          1 ≤ ((Fintype.card V - 1).factorial : ℝ) * a * b := by
      have h := ih (V := {j : V // j ≠ i}) ((card_drop i).trans (by omega)) (dropVertex G i)
      rwa [complement_drop, card_drop] at h
    choose a b ha hb hA hB hprod using section_estimate
    refine ⟨_, _, ?_, ?_, grid_pyramid l.pos l.feasible ha hA, hpyr l hm hy hb hB,
      pyramid_product l.pos hy hxy ha hb hprod⟩
    · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (l.pos i).le (ha i)) (Nat.cast_nonneg _)
    · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hy i).le (hb i)) (Nat.cast_nonneg _)

/-- For complementary clique polytopes the grid count lower bounds can
be chosen with product at least the reciprocal factorial. -/
theorem grid_mahler (G : SimpleGraph V) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ GridLower G a ∧ GridLower Gᶜ b ∧
      1 ≤ ((Fintype.card V).factorial : ℝ) * a * b :=
  mahler_of_dual (@GridLower) (@grid_zero_dim)
    (fun l hm hy hb hB => grid_pyramid hy (l.compl_feasible hm) hb hB) _ rfl G

end
end KiwiLean.P6a
