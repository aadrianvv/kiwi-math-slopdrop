import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic
/-! The simple-graph cut count giving the upper degree constraint.
The diagonal loss is exactly one for every vertex in the chosen set. -/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace KiwiLean.R007
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
def inDegree (G:SimpleGraph V)(s:Finset V)(j:V):ℕ := ((G.neighborFinset j)∩s).card
theorem inDegree_sum (G:SimpleGraph V)(s:Finset V)(j:V):
    inDegree G s j=∑i∈s,if G.Adj i j then (1:ℕ) else 0 := by
  rw [Finset.sum_boole]
  unfold inDegree
  congr 1
  ext i
  simp [SimpleGraph.adj_comm,and_comm]
theorem cut_degree_count (G:SimpleGraph V)(s:Finset V):
    ∑i∈s,G.degree i=∑j:V,inDegree G s j := by
  have E (i:V):G.degree i=∑j:V,if G.Adj i j then (1:ℕ) else 0 := by
    rw [Finset.sum_boole,←SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x; simp
  simp_rw [E,inDegree_sum]
  exact Finset.sum_comm
theorem top_cut (G:SimpleGraph V)(s:Finset V)(full:∀i∈s,s.card≤G.degree i):
    (∑i∈s,G.degree i)+s.card≤∑i:V,min s.card (G.degree i) := by
  have one (j:V):inDegree G s j+(if j∈s then 1 else 0)≤min s.card (G.degree j) := by
    by_cases hj:j∈s
    · have h: G.neighborFinset j∩s ⊆ s.erase j := by
        intro x hx
        have ⟨a,b⟩:=Finset.mem_inter.mp hx
        exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp a).ne',b⟩
      have c:=card_le_card h
      rw [ite_eq_left hj,min_eq_left (full j hj)]
      unfold inDegree
      have := Finset.card_erase_add_one hj
      omega
    · simp only [ite_eq_right hj,Nat.add_zero,le_min_iff]
      exact ⟨card_le_card Finset.inter_subset_right,card_le_card Finset.inter_subset_left⟩
  have E:(∑j:V,if j∈s then (1:ℕ) else 0)=s.card:=by
    rw [Finset.sum_boole]; simp
  rw [cut_degree_count,←E,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun j _=>by simpa only [E] using one j)
#print axioms cut_degree_count
#print axioms top_cut
end KiwiLean.R007