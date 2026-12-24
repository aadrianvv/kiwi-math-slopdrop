import KiwiLean.P7a.Basic

/-!
The balanced blow-up of the three-by-four array.
We use `q` full copies of the array and a subset of a final copy, so only
edges within the last copy are lost in the lower estimate.
-/

open Finset

namespace KiwiLean.P7a
namespace ArrayGraph

abbrev Cell := Fin 3 × Fin 4

def linked (a b : Cell) : Prop := a.1 ≠ b.1 ∧ a.2 ≠ b.2

instance : DecidableRel linked := fun a b => by unfold linked; infer_instance

theorem six (a : Cell) : (∑ b, if linked a b then 1 else 0 : ℕ) = 6 := by
  have row : ∀ i : Fin 3, #{k : Fin 3 | i ≠ k} = 2 := by decide
  have col : ∀ i : Fin 4, #{k : Fin 4 | i ≠ k} = 3 := by decide
  rw [← card_filter, ← Finset.univ_product_univ]
  unfold linked
  rw [filter_product (a.1 ≠ ·) (a.2 ≠ ·), card_product, row, col]

theorem two (a b : Cell) (h : linked a b) :
    #{c | linked a c ∧ linked b c} = 2 := by
  have row : ∀ i j : Fin 3, i ≠ j → #{k : Fin 3 | i ≠ k ∧ j ≠ k} = 1 := by decide
  have col : ∀ i j : Fin 4, i ≠ j → #{k : Fin 4 | i ≠ k ∧ j ≠ k} = 2 := by decide
  have hc : {c ∈ (univ : Finset Cell) | linked a c ∧ linked b c} =
      {i ∈ (univ : Finset (Fin 3)) | a.1 ≠ i ∧ b.1 ≠ i} ×ˢ
        {j ∈ (univ : Finset (Fin 4)) | a.2 ≠ j ∧ b.2 ≠ j} := by
    ext
    simp [linked, and_assoc, and_left_comm]
  rw [hc, card_product, row _ _ h.1, col _ _ h.2]

abbrev Vertex (q : ℕ) (s : Finset Cell) := (Fin q × Cell) ⊕ ↥s

variable {q : ℕ} {s : Finset Cell}

def cell : Vertex q s → Cell
  | .inl v => v.2
  | .inr v => v.1

theorem sum_cell (q : ℕ) (s : Finset Cell) (f : Cell → ℕ) :
    (∑ v : Vertex q s, f (cell v)) = q * ∑ a, f a + ∑ a ∈ s, f a := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
    sum_subtype s (p := (· ∈ s)) (F := inferInstanceAs (Fintype ↥s)) (fun _ => Iff.rfl) f]
  simp [cell]

theorem vertex_card (q : ℕ) (s : Finset Cell) :
    Fintype.card (Vertex q s) = 12 * q + s.card := by
  simp [Vertex, Cell, mul_comm]

/-- Count ordered adjacent pairs, dropping pairs within the partial copy. -/
theorem pairs (q : ℕ) (s : Finset Cell) :
    72 * q^2 + 12 * q * s.card ≤
      ∑ v : Vertex q s, ∑ w : Vertex q s, if linked (cell v) (cell w) then 1 else 0 := by
  let f (a b : Cell) : ℕ := if linked a b then 1 else 0
  have six' (b : Cell) : ∑ a, f a b = 6 := by
    rw [← six b]
    simp [f, linked, ne_comm]
  have h (a : Cell) : ∑ w : Vertex q s, f a (cell w) = q * 6 + ∑ b ∈ s, f a b := by
    rw [sum_cell, show ∑ b, f a b = 6 from six a]
  change _ ≤ ∑ v : Vertex q s, ∑ w : Vertex q s, f (cell v) (cell w)
  simp_rw [h]
  rw [sum_cell q s (fun a => q * 6 + ∑ b ∈ s, f a b), sum_add_distrib,
    sum_comm (s := univ) (t := s)]
  simp only [six', sum_const, smul_eq_mul, card_univ, show Fintype.card Cell = 12 by simp [Cell]]
  rw [sum_add_distrib, sum_const, smul_eq_mul]
  ring_nf
  omega

/-- Two vertices are adjacent exactly when they differ in both array coordinates. -/
def graph (q : ℕ) (s : Finset Cell) : SimpleGraph (Vertex q s) where
  Adj v w := linked (cell v) (cell w)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (graph q s).Adj := fun v w =>
  inferInstanceAs (Decidable (linked (cell v) (cell w)))

theorem count_edges (q : ℕ) (s : Finset Cell) :
    72 * (q : ℝ)^2 + 12 * q * s.card ≤ 2 * edges (graph q s) := by
  have hd (v : Vertex q s) : (graph q s).degree v =
      ∑ w : Vertex q s, if linked (cell v) (cell w) then 1 else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      card_filter]
    rfl
  have he : 72 * q^2 + 12 * q * s.card ≤ 2 * (graph q s).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp_rw [hd]
    exact pairs q s
  unfold edges
  exact_mod_cast he

theorem count_common {v w : Vertex q s} (h : (graph q s).Adj v w) :
    2 * (q : ℝ) ≤ codeg (graph q s) v w ∧ codeg (graph q s) v w ≤ 2 * q + 2 := by
  let p (c : Cell) := linked (cell v) c ∧ linked (cell w) c
  have hp : (univ.filter p).card = 2 := two _ _ h
  have hs : (s.filter p).card ≤ 2 :=
    (card_le_card (filter_subset_filter p (subset_univ s))).trans_eq hp
  have he : (graph q s).neighborFinset v ∩ (graph q s).neighborFinset w =
      univ.filter (fun z : Vertex q s => p (cell z)) := by
    ext z
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
    rfl
  unfold codeg
  rw [he, card_filter, sum_cell q s (fun a => if p a then 1 else 0),
    ← card_filter, ← card_filter, hp]
  exact_mod_cast (show 2 * q ≤ q * 2 + (s.filter p).card ∧
    q * 2 + (s.filter p).card ≤ 2 * q + 2 by omega)

end ArrayGraph

open ArrayGraph in
/-- The balanced three-by-four array yields the baseline book bound. -/
theorem baseline (n : ℕ) (hn : 12 ≤ n) :
    Attains n ((n : ℝ) ^ 2 / 4 - 100) ((n : ℝ) / 6 + 2) := by
  let q := n / 12
  have hr : n % 12 < 12 := Nat.mod_lt _ (by decide)
  have hc : n % 12 ≤ (univ : Finset Cell).card := by simpa [Cell] using hr.le
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq hc
  have heq : 12 * q + s.card = n := hs ▸ Nat.div_add_mod n 12
  have heq' : 12 * (q : ℝ) + s.card = n := by exact_mod_cast heq
  refine ⟨Vertex q s, inferInstance, inferInstance, graph q s, inferInstance,
    (vertex_card q s).trans heq, ?_, ?_, ?_⟩
  · intro v w h
    have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by unfold q; omega)
    linarith [(count_common h).1]
  · have hs' : (s.card : ℝ) < 12 := by exact_mod_cast hs.trans_lt hr
    rw [← heq']
    nlinarith [count_edges q s, Nat.cast_nonneg (α := ℝ) s.card]
  · intro v w h
    linarith [(count_common h).2, Nat.cast_nonneg (α := ℝ) s.card]

end KiwiLean.P7a
