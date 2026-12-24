import KiwiLean.R404.TriangularTerminalGeometry
import KiwiLean.R404.TriangularVolumeTupleExpansion

/-! R404 / K1613, §2. On the *actual* triangular lattice, reveal every
reservoir which contains one of the marked sites. Disjointness implies
that at most the number of marks is lost, even with repeated sites.
The joint cluster-membership test is now visible from the complement
of the retained interiors; no independence from marked sites is presumed. -/
noncomputable section
open Set Function
open scoped Classical BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry
variable {ι : Type*} (G : ReservoirGeometry ι)

def retain (A : Finset ι) {m : ℕ} (x : Fin m → Site) : Finset ι :=
  A.filter fun i => ¬ ∃ j, x j ∈ G.interior i

theorem lost_le_marks (A : Finset ι) {m : ℕ} (x : Fin m → Site) :
    A.card - m ≤ (G.retain A x).card := by
  classical
  let T := A.filter fun i => ∃ j, x j ∈ G.interior i
  have hits (i : ↥T) : ∃ j, x j ∈ G.interior i.val := (Finset.mem_filter.mp i.property).2
  let f (i : ↥T) : Fin m := Classical.choose (hits i)
  have f_inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    by_contra hij
    have hi : x (f i) ∈ G.interior i.val := Classical.choose_spec (hits i)
    have hj : x (f j) ∈ G.interior j.val := Classical.choose_spec (hits j)
    rw [← h] at hj
    exact Set.disjoint_left.mp (G.disjoint hij) hi hj
  have hc : T.card ≤ m := by simpa using Fintype.card_le_of_injective f f_inj
  have hsum : T.card + (G.retain A x).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun i => ∃ j, x j ∈ G.interior i)
  omega

/-- Only indices in U remain hidden, including when U is empty. -/
def sublayout (U : Finset ι) : ReservoirGeometry ↥U where
  interior i := G.interior i.val
  boundary i := G.boundary i.val
  disjoint _i _j hij := G.disjoint (fun h => hij (Subtype.ext h))
  boundary_visible i j := G.boundary_visible i.val j.val
  separates i := G.separates i.val
  connected i := G.connected i.val
  origin_visible i := G.origin_visible i.val

theorem exterior_subset_sublayout (U : Finset ι) : G.exterior ⊆ (G.sublayout U).exterior :=
  fun _ hx i => hx i.val

theorem open_sublayout {ω : Config} (h : G.BoundariesOpen ω) (U : Finset ι) :
    (G.sublayout U).BoundariesOpen ω := fun i => h i.val

theorem mark_visible (A : Finset ι) {m : ℕ} (x : Fin m → Site) (j : Fin m) :
    x j ∈ (G.sublayout (G.retain A x)).exterior :=
  fun i hx => (Finset.mem_filter.mp i.property).2 ⟨j,hx⟩

theorem joint_marked_read (A : Finset ι) {m : ℕ} (x : Fin m → Site)
    {ω ω' : Config} (ho : G.BoundariesOpen ω) (ho' : G.BoundariesOpen ω')
    (he : Set.EqOn ω ω' (G.sublayout (G.retain A x)).exterior) :
    ω ∈ jointOrigin x ↔ ω' ∈ jointOrigin x := by
  let H := G.sublayout (G.retain A x)
  have eqC := H.exteriorCluster_eq_of_agrees he
  apply forall_congr'
  intro j
  have hv := G.mark_visible A x j
  rw [H.mem_originCluster_iff_exterior (G.open_sublayout ho _) hv,
    H.mem_originCluster_iff_exterior (G.open_sublayout ho' _) hv,eqC]

theorem sublayout_attached {ω : Config} {i : ι} (h : G.Attached ω i)
    (U : Finset ι) (hi : i ∈ U) : (G.sublayout U).Attached ω ⟨i,hi⟩ := by
  obtain ⟨z,hz,hw⟩ := h
  have hs : G.exteriorSites ω ⊆ (G.sublayout U).exteriorSites ω :=
    fun _ hy => ⟨hy.1,G.exterior_subset_sublayout U hy.2⟩
  exact ⟨z,hz,(show Walk (G.exteriorSites ω) 0 z from hw).mono hs⟩

#print axioms lost_le_marks
#print axioms joint_marked_read
end KiwiLean.R404.Triangular.ReservoirGeometry
