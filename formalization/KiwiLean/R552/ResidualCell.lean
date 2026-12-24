import KiwiLean.R552.RectangularLimit
import KiwiLean.R552.DisjointSum

/-!
# Canonical orientation and labels for residual cells

Orient the smaller side to the left, and relabel both sides by finite
ordinals. The polynomial and the bound on missing incidences survive.
-/

set_option autoImplicit false
noncomputable section
open SimpleGraph Polynomial
namespace KiwiLean.R552.Profile

structure Cell where
  size : ℕ
  gap : ℕ
  graph : SimpleGraph (Fin size ⊕ Fin (size+gap))

namespace Cell

def poly (c : Cell) : ℕ[X] := matchingPolynomial c.graph
def count (c : Cell) : ℕ → ℕ := Near.count c.graph

variable {c : Cell} {r : ℕ}

lemma degree (h : Near c.graph r) : c.poly.natDegree ≤ c.size := by
  classical
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  rw [poly,coeff_matchingPolynomial]
  have hi : IsEmpty (SizedMatching c.graph t) := ⟨fun M => by
    have hu := h.card_left M.2.1
    rw [M.2.2,Fintype.card_fin] at hu
    omega⟩
  exact Nat.card_of_isEmpty

lemma count_zero (h : Near c.graph r) (ha : 3*r < c.size) : 0 < c.count 0 := by
  exact h.count_zero (by simpa using ha) (by simp)

variable {A B : Type} {G : SimpleGraph (A ⊕ B)}

private lemma switched (h : Near G r) :
    Near (G.comap (Equiv.sumComm B A)) r := by
  refine ⟨?_,fun y => ?_,fun x => ?_⟩
  · intro a b he
    have h' := h.sub (comap_adj.mp he)
    rcases a with a | a <;> rcases b with b | b <;>
      simp [completeBipartiteGraph_adj] at h' ⊢
  · refine le_trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight ?_))) (h.right y)
    intro x
    exact not_congr (G.adj_comm _ _)
  · refine le_trans (le_of_eq (Nat.card_congr (Equiv.subtypeEquivRight ?_))) (h.left x)
    intro y
    exact not_congr (G.adj_comm _ _)

private lemma relabel (h : Near G r) {U W : Type} (e : U ≃ A) (f : W ≃ B) :
    Near (G.comap (Equiv.sumCongr e f)) r := by
  refine ⟨?_,fun x => ?_,fun y => ?_⟩
  · intro a b he
    have h' := h.sub (comap_adj.mp he)
    rcases a with a | a <;> rcases b with b | b <;>
      simp [completeBipartiteGraph_adj] at h' ⊢
  · exact le_trans (le_of_eq (Nat.card_congr (f.subtypeEquiv (fun _ => Iff.rfl)))) (h.left (e x))
  · exact le_trans (le_of_eq (Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)))) (h.right (f y))

variable [Fintype A] [Fintype B]

private theorem oriented (h : Near G r) (hle : Fintype.card A ≤ Fintype.card B) :
    ∃ c : Cell, c.size = Fintype.card A ∧ c.size+c.gap = Fintype.card B ∧
      c.poly = matchingPolynomial G ∧ Near c.graph r := by
  let e := (Fintype.equivFin A).symm
  let f := (Fintype.equivFinOfCardEq
    (Nat.add_sub_of_le hle).symm).symm
  refine ⟨⟨Fintype.card A,Fintype.card B-Fintype.card A,
    G.comap (Equiv.sumCongr e f)⟩,rfl,Nat.add_sub_of_le hle,?_,relabel h e f⟩
  exact matchingPolynomial_iso (SimpleGraph.Iso.comap _ G)

theorem realize (h : Near G r) :
    ∃ c : Cell, c.size = min (Fintype.card A) (Fintype.card B) ∧
      2*c.size+c.gap = Fintype.card A + Fintype.card B ∧
      c.poly = matchingPolynomial G ∧ Near c.graph r := by
  rcases le_total (Fintype.card A) (Fintype.card B) with hle | hle
  · obtain ⟨c,ha,hb,hp,hc⟩ := oriented h hle
    exact ⟨c,by omega,by omega,hp,hc⟩
  · obtain ⟨c,ha,hb,hp,hc⟩ := oriented (switched h) hle
    exact ⟨c,by omega,by omega,hp.trans (matchingPolynomial_iso (SimpleGraph.Iso.comap _ G)),hc⟩

#print axioms degree
#print axioms realize
end Cell
end KiwiLean.R552.Profile
