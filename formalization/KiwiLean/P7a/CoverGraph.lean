module

public import KiwiLean.P7a.Basic

/-! Complete bipartite graphs with one new independent vertex per covering rectangle. -/

@[expose] public section
namespace KiwiLean.P7a.Rectangles

open Finset Sum

noncomputable section

variable {a b : ℕ} {R : Type} (A : R → Finset (Fin a)) (B : R → Finset (Fin b))

private abbrev Vertex (a b : ℕ) (R : Type) := (Fin a ⊕ Fin b) ⊕ R

private def relation : Vertex a b R → Vertex a b R → Prop
  | inl (inl _), inl (inr _) | inl (inr _), inl (inl _) => True
  | inl (inl x), inr v | inr v, inl (inl x) => x ∈ A v
  | inl (inr y), inr v | inr v, inl (inr y) => y ∈ B v
  | _, _ => False

private def graph : SimpleGraph (Vertex a b R) where
  Adj := relation A B
  symm := ⟨by rintro ((x|y)|v) ((x'|y')|v') <;> exact id⟩
  loopless := ⟨by rintro ((x|y)|v) <;> exact id⟩

private instance decAdj : DecidableRel (graph A B).Adj := by
  rintro ((x|y)|v) ((x'|y')|v') <;> simp only [graph, relation] <;> infer_instance

variable [Fintype R]

private theorem degree_sum (x : Vertex a b R) :
    (graph A B).degree x = ∑ y, if (graph A B).Adj x y then 1 else 0 := by
  rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

private theorem incidence {n : ℕ} (S : R → Finset (Fin n)) :
    (∑ x, ∑ v, if x ∈ S v then 1 else 0) = ∑ v, (S v).card := by
  rw [sum_comm]
  simp

private theorem edge_count :
    (graph A B).edgeFinset.card = a*b + ∑ v, (A v).card + ∑ v, (B v).card := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [degree_sum A B]
  simp only [Fintype.sum_sum_type, graph, relation, ite_true, ite_false,
    sum_const_zero, zero_add, add_zero, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  rw [incidence, incidence]
  simp only [← card_filter, filter_mem_eq_inter, univ_inter]
  ring

variable [DecidableEq R]

private theorem codegree_sum (x y : Vertex a b R) :
    codeg (graph A B) x y =
      ↑(∑ z, if (graph A B).Adj x z ∧ (graph A B).Adj y z then 1 else 0 : ℕ) := by
  rw [codeg, ← card_filter]
  congr 2
  ext
  simp

private theorem codegree_AB (x : Fin a) (y : Fin b) :
    codeg (graph A B) (inl (inl x)) (inl (inr y)) =
    ↑(univ.filter fun v => x ∈ A v ∧ y ∈ B v).card := by
  rw [codegree_sum]
  congr 1
  simp [Fintype.sum_sum_type, graph, relation]
  rw [card_filter]
  apply sum_congr rfl
  intro v _
  split
  · exact ite_eq_left (by assumption)
  · exact ite_eq_right (by assumption)

private theorem codegree_AR (x : Fin a) (v : R) :
    codeg (graph A B) (inl (inl x)) (inr v) = ↑(B v).card := by
  rw [codegree_sum]
  congr 1
  simp [Fintype.sum_sum_type, graph, relation]

private theorem codegree_BR (y : Fin b) (v : R) :
    codeg (graph A B) (inl (inr y)) (inr v) = ↑(A v).card := by
  rw [codegree_sum]
  congr 1
  simp [Fintype.sum_sum_type, graph, relation]

/-- The old edges count their covering rectangles. Edges to a new vertex
count the vertices on the opposite side of the corresponding rectangle. -/
theorem attains {r d u : ℕ} {m : ℝ} (hr : Fintype.card R = r)
    (hA : ∀ v, 1 ≤ (A v).card ∧ (A v).card ≤ d)
    (hB : ∀ v, 1 ≤ (B v).card ∧ (B v).card ≤ d)
    (hc : ∀ x y, let n := (univ.filter fun v => x ∈ A v ∧ y ∈ B v).card;
                  1 ≤ n ∧ n ≤ u)
    (hm : m < (a:ℝ)*b + ↑(∑ v, (A v).card) + ↑(∑ v, (B v).card)) :
    Attains (a+b+r) m (max (u:ℝ) d) := by
  let G := graph A B
  have bounds : ∀ x y, G.Adj x y → 1 ≤ codeg G x y ∧ codeg G x y ≤ max (u:ℝ) d := by
    have old (x : Fin a) (y : Fin b) :
        1 ≤ codeg G (inl (inl x)) (inl (inr y)) ∧
        codeg G (inl (inl x)) (inl (inr y)) ≤ max (u:ℝ) d := by
      rw [codegree_AB]
      exact ⟨by exact_mod_cast (hc x y).1, le_max_of_le_left (by exact_mod_cast (hc x y).2)⟩
    have left (x : Fin a) (v : R) :
        1 ≤ codeg G (inl (inl x)) (inr v) ∧
        codeg G (inl (inl x)) (inr v) ≤ max (u:ℝ) d := by
      rw [codegree_AR]
      exact ⟨by exact_mod_cast (hB v).1, le_max_of_le_right (by exact_mod_cast (hB v).2)⟩
    have right (y : Fin b) (v : R) :
        1 ≤ codeg G (inl (inr y)) (inr v) ∧
        codeg G (inl (inr y)) (inr v) ≤ max (u:ℝ) d := by
      rw [codegree_BR]
      exact ⟨by exact_mod_cast (hA v).1, le_max_of_le_right (by exact_mod_cast (hA v).2)⟩
    have symm (x y) : codeg G x y = codeg G y x := by rw [codeg, codeg, inter_comm]
    rintro ((x|y)|v) ((x'|y')|v') h
    · contradiction
    · exact old x y'
    · exact left x v'
    · rw [symm]
      exact old x' y
    · contradiction
    · exact right y v'
    · rw [symm]
      exact left x' v
    · rw [symm]
      exact right y' v
    · contradiction
  refine ⟨_, _, _, G, _, ?_, fun x y h => (bounds x y h).1,
          ?_, fun x y h => (bounds x y h).2⟩
  · simp [Vertex, hr]
  · rw [edges, edge_count, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    exact hm

/-- Fill the sides of each rectangle to the required size. -/
theorem enlarge {r d : ℕ} {m : ℝ} (hr : Fintype.card R = r)
    (hA : ∀ v, (A v).card ≤ d) (hB : ∀ v, (B v).card ≤ d)
    (hc : ∀ x y, ∃ v, x ∈ A v ∧ y ∈ B v)
    (hda : d ≤ a) (hdb : d ≤ b) (hd : 0 < d)
    (hm : m < (a:ℝ)*b + 2*r*d) :
    Attains (a+b+r) m (max (r:ℝ) d) := by
  choose A' hsubA _ hA' using fun v =>
    exists_subsuperset_card_eq (subset_univ (A v)) (hA v) (by simpa using hda)
  choose B' hsubB _ hB' using fun v =>
    exists_subsuperset_card_eq (subset_univ (B v)) (hB v) (by simpa using hdb)
  apply attains A' B' hr
  · intro v
    rw [hA' v]
    exact ⟨hd, le_rfl⟩
  · intro v
    rw [hB' v]
    exact ⟨hd, le_rfl⟩
  · intro x y
    obtain ⟨v,hx,hy⟩ := hc x y
    exact ⟨card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hsubA v hx, hsubB v hy⟩⟩,
      (card_le_univ _).trans_eq hr⟩
  · simp only [hA', hB', sum_const, card_univ, hr, smul_eq_mul, Nat.cast_mul]
    linarith

end
end KiwiLean.P7a.Rectangles
