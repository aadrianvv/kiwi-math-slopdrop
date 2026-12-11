import KiwiLean.Wave5_7.Tree

namespace KiwiLean.Wave5_7

open Relation Finset SimpleGraph
open scoped Classical
variable {T V E : Type*} [Fintype T] [Fintype V]

/-- A finite tree decomposition in the usual bag formulation. Edges are
specified by their endpoints, independently of the choices of covering bags. -/
structure TreeBags (ends : E → V × V) (S : Finset E) (w : ℕ) where
  tree : SimpleGraph T
  isTree : tree.IsTree
  bag : T → Finset V
  size : ∀ t, (bag t).card ≤ w+1
  coversVertex : ∀ v, ∃ t, v ∈ bag t
  coversEdge : ∀ e ∈ S, ∃ t, (ends e).1 ∈ bag t ∧ (ends e).2 ∈ bag t
  occurrenceConnected : ∀ v : V, (tree.induce {t | v ∈ bag t}).Preconnected

/-- Bounded-treewidth upper bound for a finite simple unweighted graph
represented by a finite edge set with distinct unordered endpoint pairs.
The only size assumption on the terminals is a connecting subgraph with
at most L edges; it need not be a tree. -/
theorem exact_sparsifier_bounded_width (ends : E → V × V) (S : Finset E)
    (X : Finset V) (w L : ℕ) (D : TreeBags (T:=T) ends S w)
    (hX : X.Nonempty) (hloop : ∀ e ∈ S, (ends e).1 ≠ (ends e).2)
    (hsimple : Set.InjOn (fun e => ({(ends e).1,(ends e).2} : Finset V)) ↑S)
    {F : Finset E} (hF : F ⊆ S) (hL : F.card ≤ L) (hConn : connects ends F X) :
    ∃ K : Finset E, Preserves ends S K X ∧
      K.card ≤ 2*X.card*((w+1).choose 2) + 4*X.card*(2^(2*w+2)*L) := by
  classical
  let assign (v : V) := Classical.choose (D.coversVertex v)
  have hv (v : V) : v ∈ D.bag (assign v) := Classical.choose_spec (D.coversVertex v)
  obtain ⟨x,hx⟩ := hX
  let root := assign x
  let homes := X.image assign
  have hr : root ∈ homes := Finset.mem_image_of_mem _ hx
  let R := rootIndex D.tree D.isTree root
  let C := R.homeCore homes hr
  let home (e : E) := if he : e ∈ S then Classical.choose (D.coversEdge e he) else root
  have hp (e : E) (he : e ∈ S) :
      (ends e).1 ∈ D.bag (home e) ∧ (ends e).2 ∈ D.bag (home e) := by
    simpa [home,he] using Classical.choose_spec (D.coversEdge e he)
  apply exact_sparsifier_of_rooted_core C ends D.bag home S X w L hConn hF hL D.size hp
    hloop hsimple (rootedBagPath D.tree D.isTree root D.bag D.occurrenceConnected)
  · intro v hV
    refine ⟨assign v,?_ ,hv v⟩
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hV))
  · have H := R.homeCore_card homes hr
    have H' : homes.card ≤ X.card := Finset.card_image_le
    exact H.trans (by omega)

#print axioms exact_sparsifier_bounded_width
end KiwiLean.Wave5_7
