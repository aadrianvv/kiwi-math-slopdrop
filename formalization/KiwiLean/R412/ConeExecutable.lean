import KiwiLean.R412.ConeList

/-!
# R412: the complete adjacency-matrix tree-list kernel

The vertex set is the conventional finite input alphabet. There is
no root, edge order, demand rule or tree oracle to supply. Along
with n² outputs we bound the whole record of star splits, cone
attachments and predecessor-tree operations, and bound the size of
every materialized integer price.
-/

set_option autoImplicit false
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run
open Perturbation Routing

variable {n : ℕ}

def treeList (g : Adj (Fin n)) :=
  if h : 0 < n then forest g (List.finRange n) ⟨0,h⟩ else []

theorem treeList_spec (g : Adj (Fin n)) {G : SimpleGraph (Fin n)} (H : Represents g G)
    (hg : G.Connected) (hn : 2 ≤ n) :
    let l := treeList g
    l.length = n^2 ∧
    TreeList G (fun i : Fin (n^2) => (member l i.val).graph) (allowance 55296 3 n) ∧
    (∑ i ∈ range (n^2), (member l i).steps) ≤ n^2*((2*(6*levels n)+2)*n) := by
  have hp : 0 < n := by omega
  have hc : 2 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have he := forest_spec ⟨0,hp⟩ H List.mem_finRange hg hc
  rw [Fintype.card_fin] at he
  rw [treeList,dite_eq_left hp]
  refine ⟨he.1,he.2.1,?_⟩
  refine (sum_le_sum (g := fun _ => (2*(6*levels n)+2)*n)
    (fun i hi => he.2.2 i (mem_range.mp hi))).trans ?_
  rw [sum_const,card_range,smul_eq_mul]

theorem stored_prices (g : Adj (Fin n)) {G : SimpleGraph (Fin n)} (H : Represents g G)
    (hg : G.Connected) (hn : 2 ≤ n) (hj : 0 < n) (t : ℕ) (ht : t ≤ n^2) :
    let L := rounds g (List.finRange n) (names H).src (names H).dst ⟨0,hj⟩ t
    L.entries.card ≤ n^2 ∧ ∀ p ∈ L.entries, 0 < p.2 ∧ p.2 ≤ 2^((2*n)*(n^2)) := by
  have he := price_bits ⟨0,hj⟩ H List.mem_finRange hg (by rwa [Fintype.card_fin]) t
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at he
  refine ⟨he.1,fun p hp => ⟨(he.2 p hp).1,(he.2 p hp).2.trans ?_⟩⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

#print axioms treeList_spec
#print axioms stored_prices
end KiwiLean.R412.Stretch.Cone.Run
