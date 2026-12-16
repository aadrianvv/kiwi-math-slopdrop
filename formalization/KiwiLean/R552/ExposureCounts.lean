import KiwiLean.R552.ChangedEdges

/-!
# Splitting the exact matching cardinality by an exposure

Expose every selected edge in L, but apply the cutoff only to a subset W
of wrong edges. On the discarded side, expose just the wrong edges, so
that the remaining completion count is bounded by the block graph.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Profile

open Sparse
variable {ι α : Type*} [DecidableEq ι] [Fintype α]

private lemma select (L : Finset ι) (u : α → Finset ι)
    (P : Finset ι → Prop) [DecidablePred P] :
    (∑ F ∈ L.powerset with P F, fiber L u F) = Nat.card {a // P (L ∩ u a)} := by
  classical
  simp only [fiber,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq]
  have hh : L ∩ u a ∈ L.powerset := mem_powerset.mpr inter_subset_left
  simp [hh]

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

def exposed (L W : Finset (Sym2 V)) (r : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  exact L.powerset.filter fun F => IsMatching G F ∧ (W ∩ F).card ≤ r

omit [Fintype V] in
lemma mem_exposed {F L W : Finset (Sym2 V)} {r : ℕ} :
    F ∈ exposed G L W r ↔ F ⊆ L ∧ IsMatching G F ∧ (W ∩ F).card ≤ r := by
  classical
  simp only [exposed,mem_filter,mem_powerset]

def bundled (L : Finset (Sym2 V)) (k : ℕ) := fiber L (fun M : SizedMatching G k => M.1)

theorem split_exposure {W L : Finset (Sym2 V)} (hW : W ⊆ L) (r k : ℕ) :
    matchingCount G k =
      (∑ F ∈ exposed G L W r, bundled G L k F) + omitted W r (bundled G W k) := by
  classical
  rw [matchingCount,exposed,omitted,bundled,bundled,select,select]
  have hp (M : SizedMatching G k) : IsMatching G (L ∩ M.1) :=
    M.2.1.mono inter_subset_right
  simp only [hp,true_and,← inter_assoc,inter_eq_left.mpr hW,Nat.card_eq_fintype_card]
  conv_rhs => rw [Fintype.card_subtype,Fintype.card_subtype]
  rw [← card_univ]
  simpa only [not_le] using (card_filter_add_card_filter_not
    (s := (univ : Finset (SizedMatching G k))) (fun M => (W ∩ M.val).card ≤ r)).symm

theorem omitted_graph {q d : ℕ} (H : SimpleGraph (BlockVertices q d))
    (hd : 0 < d) (r k : ℕ) :
    (omitted (additions H (blockGraph q d)) r
      (bundled H (additions H (blockGraph q d)) k) : ℝ) ≤
    tail (additions H (blockGraph q d)).card d r * matchingCount (blockGraph q d) k := by
  apply omitted_bound
  intro F hF _
  rw [bundled,fiber_eq_prescribed hF]
  exact prescribed_bound hd H k F

#print axioms split_exposure
#print axioms omitted_graph
end KiwiLean.R552.Profile
