import KiwiLean.R552.Exceptional
import KiwiLean.R552.TypicalNeighbor
import KiwiLean.R552.CutTransitive

/-!
# Opposite classes are unique and distinct

Majority overlap gives a simultaneous good witness, and two vertices
facing the same regular cut have majority codegree. The absence of
fixed points follows from the actual local triangle budget.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ}

omit [Fintype V] in
lemma meet_lower (A B C : Finset V) :
    (↑(A ∩ C).card : ℝ) + (↑(B ∩ C).card : ℝ) ≤ (C.card : ℝ) + (↑(A ∩ B).card : ℝ) := by
  have h1 : (A ∩ C) ∪ (B ∩ C) ⊆ C := union_subset inter_subset_right inter_subset_right
  have h2 : (A ∩ C) ∩ (B ∩ C) ⊆ A ∩ B :=
    fun _ hz => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hz).1).1,
      (mem_inter.mp (mem_inter.mp hz).2).1⟩
  exact_mod_cast (card_union_add_card_inter (A ∩ C) (B ∩ C)).symm.le.trans
    (Nat.add_le_add (card_le_card h1) (card_le_card h2))

lemma Small.witness (h : Small G d) {a b : V} (ha : Good G d a) (hb : Good G d b)
    {S : Finset V} (h1 : S ⊆ G.neighborFinset a) (h2 : S ⊆ G.neighborFinset b)
    (hs : (d:ℝ) < 2 * S.card) :
    ∃ w ∈ S, Faces G d a w ∧ Faces G d b w := by
  by_contra hn
  have he : S ⊆ exceptions G d ∪ fails G d a ∪ fails G d b := by
    intro w hw
    by_contra hw'
    simp only [mem_union,mem_exceptions,not_or,not_not] at hw'
    exact hn ⟨w,hw,faces_of_not_fails G (h1 hw) hw'.1.1 hw'.1.2,
      faces_of_not_fails G (h2 hw) hw'.1.1 hw'.2⟩
  have hu : (S.card : ℝ) ≤ ((exceptions G d).card:ℝ) + (fails G d a).card + (fails G d b).card := by
    exact_mod_cast (card_le_card he).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  linarith [h.exceptions_few,fails_few G h.regular h.pos ha,fails_few G h.regular h.pos hb]

lemma Small.same_cut (h : Small G d) {a u v : V} (ha : Good G d a)
    (hu : Faces G d a u) (hv : Faces G d a v) : v ∈ cut G d u := by
  rw [mem_cut,common]
  linarith [meet_lower (G.neighborFinset u) (G.neighborFinset v) (cut G d a),
    faces_overlap G h.regular hu,faces_overlap G h.regular hv,(good_cut G h.regular h.pos ha).2]

lemma Small.triangle_overlap (h : Small G d) {a : V} (ha : Good G d a) :
    500 * (↑(G.neighborFinset a ∩ cut G d a).card : ℝ) ≤ d := by
  let S := G.neighborFinset a ∩ cut G d a
  have he : (∑ _u ∈ S, (d:ℝ)) ≤ ∑ u ∈ S, 2 * common G a u :=
    sum_le_sum fun _ hu => ((mem_cut G).mp (mem_inter.mp hu).2).le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hu : (∑ u ∈ S, common G a u) ≤ triangleAt G a :=
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun u _ _ => common_nonneg G a u
  apply le_of_mul_le_mul_right _ h.pos
  dsimp [S] at he hu
  linarith [ha.2]

lemma Small.distinct_cut (h : Small G d) {a w : V} (ha : Good G d a)
    (hw : Faces G d a w) : w ∉ cut G d a := by
  intro hwa
  have hi := (mem_cut G).mp hwa
  unfold common at hi
  have hm := meet_lower (G.neighborFinset a) (cut G d a) (G.neighborFinset w)
  rw [inter_comm (cut G d a),G.card_neighborFinset_eq_degree,h.regular.degree_eq] at hm
  linarith [h.triangle_overlap ha,faces_overlap G h.regular hw]

#print axioms Small.witness
#print axioms Small.distinct_cut
end KiwiLean.R552.Rounding
