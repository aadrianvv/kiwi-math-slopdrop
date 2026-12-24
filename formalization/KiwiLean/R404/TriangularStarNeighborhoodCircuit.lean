import KiwiLean.R404.TriangularStarBoundarySupport
import KiwiLean.R398.WindingCircuit

/-! R404: a finite connected set of triangular sites has a simple
surrounding cycle of sites in its external vertex neighborhood.
We do not claim the entire boundary walk is simple. A nonzero
winding walk is forced by the signed star of the finite set; the
existing Kiwi winding extraction yields the required simple cycle. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical BigOperators

namespace KiwiLean.R404.Triangular

open PlaneCell

namespace LatticeWalkGraph

private def supportedWalk (S : Set Site) (a b : Site) : Prop :=
  ∃ p : latticeWalkGraph.Walk a b, ∀ z ∈ p.support, z ∈ S

private theorem supportedWalk.refl {S : Set Site} {a : Site} (ha : a ∈ S) :
    supportedWalk S a a := ⟨.nil,by simpa using ha⟩

private theorem supportedWalk.symm {S : Set Site} {a b : Site} (h : supportedWalk S a b) :
    supportedWalk S b a := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hp⟩

private theorem supportedWalk.trans {S : Set Site} {a b c : Site}
    (h₁ : supportedWalk S a b) (h₂ : supportedWalk S b c) : supportedWalk S a c := by
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  exact ⟨p.append q,fun u hu => ((SimpleGraph.Walk.mem_support_append_iff p q).mp hu).elim (hp u) (hq u)⟩

private theorem supportedWalk.edge {S : Set Site} {a b : Site} (h : latticeWalkGraph.Adj a b)
    (ha : a ∈ S) (hb : b ∈ S) : supportedWalk S a b := by
  refine ⟨h.toWalk,?_⟩
  rw [h.support_toWalk]
  intro z hz
  simp at hz
  rcases hz with rfl|rfl <;> assumption

private def walkClass (S : Set Site) (a : Site) : Set Site := {b | supportedWalk S a b}

private theorem walkClass_eq_of_supportedWalk {S : Set Site} {a b : Site} (h : supportedWalk S a b) :
    walkClass S a = walkClass S b := by
  ext c
  exact ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩

private def pickSite (S : Set Site) : Site := if h : S.Nonempty then Classical.choose h else 0

private theorem pickSite_mem {S : Set Site} (h : S.Nonempty) : pickSite S ∈ S := by
  rw [pickSite,dite_eq_left h]
  exact Classical.choose_spec h

private def walkBase (S : Set Site) (a : Site) : Site := pickSite (walkClass S a)

private theorem supported_from_walkBase {S : Set Site} {a : Site} (ha : a ∈ S) :
    supportedWalk S (walkBase S a) a :=
  (show supportedWalk S a (walkBase S a) from
    pickSite_mem (show (walkClass S a).Nonempty from ⟨a,supportedWalk.refl ha⟩)).symm

private def scanPotential (S : Set Site) (x y : ℤ) (a : Site) : ℤ :=
  if ha : a ∈ S then scan (Classical.choose (supported_from_walkBase ha)) x y else 0

/-- If every closed supported walk has zero scan, the scan on
supported edges is the difference of a vertex potential. -/
theorem exists_potential_if_no_winding_walk (S : Set Site) (x y : ℤ)
    (h : ∀ a (p : latticeWalkGraph.Walk a a), (∀ z ∈ p.support, z ∈ S) → scan p x y = 0) :
    ∃ g : Site → ℤ, ∀ a b, a ∈ S → b ∈ S → adjacent a b →
      DartLoop.lowerRay x y a b = g b - g a := by
  refine ⟨scanPotential S x y,?_⟩
  intro a b ha hb he
  let e : latticeWalkGraph.Adj a b := he
  let p := Classical.choose (supported_from_walkBase ha)
  let q := Classical.choose (supported_from_walkBase hb)
  have hp := Classical.choose_spec (supported_from_walkBase ha)
  have hq := Classical.choose_spec (supported_from_walkBase hb)
  have hBase : walkBase S a = walkBase S b :=
    congrArg pickSite (walkClass_eq_of_supportedWalk (supportedWalk.edge e ha hb))
  let r := q.reverse.copy rfl hBase.symm
  have hr (z : Site) (hz : z ∈ r.support) : z ∈ S := by
    simp only [r,SimpleGraph.Walk.support_copy,SimpleGraph.Walk.support_reverse,List.mem_reverse] at hz
    exact hq z hz
  have hE (z : Site) (hz : z ∈ e.toWalk.support) : z ∈ S := by
    rw [e.support_toWalk] at hz
    simp at hz
    rcases hz with h|h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hb
  have h₁ := h _ ((p.append e.toWalk).append r) (fun z hz =>
    ((SimpleGraph.Walk.mem_support_append_iff (p.append e.toWalk) r).mp hz).elim
      (fun hh => ((SimpleGraph.Walk.mem_support_append_iff p e.toWalk).mp hh).elim (hp z) (hE z)) (hr z))
  have h₂ := h _ (q.append q.reverse) (fun z hz =>
    ((SimpleGraph.Walk.mem_support_append_iff q q.reverse).mp hz).elim (hq z)
      (fun hh => hq z (by simpa only [SimpleGraph.Walk.support_reverse,List.mem_reverse] using hh)))
  have heScan : scan e.toWalk x y = DartLoop.lowerRay x y a b := by
    simp [scan,SimpleGraph.Walk.darts]
  have hrScan : scan r x y = scan q.reverse x y := by
    simp only [r,scan,SimpleGraph.Walk.darts_copy]
  rw [scan_append,scan_append,heScan,hrScan] at h₁
  rw [scan_append] at h₂
  rw [scanPotential,dite_eq_left hb,scanPotential,dite_eq_left ha]
  change DartLoop.lowerRay x y a b = scan q x y - scan p x y
  omega

end LatticeWalkGraph

theorem exists_exteriorNeighbors_nonzero_scan (A : Finset Site) {z : Site} (hz : z ∈ A) :
    ∃ a : Site, ∃ p : latticeWalkGraph.Walk a a,
      (∀ u ∈ p.support, u ∈ exteriorNeighbors (A : Set Site)) ∧ LatticeWalkGraph.scan p z.1 z.2 ≠ 0 := by
  by_contra hn
  have hx (a : Site) (p : latticeWalkGraph.Walk a a)
      (hp : ∀ u ∈ p.support, u ∈ exteriorNeighbors (A : Set Site)) :
      LatticeWalkGraph.scan p z.1 z.2 = 0 := by
    by_contra h
    exact hn ⟨a,p,hp,h⟩
  obtain ⟨g,hg⟩ :=
    LatticeWalkGraph.exists_potential_if_no_winding_walk (exteriorNeighbors (A : Set Site)) z.1 z.2 hx
  have hEval :
      evalCutChain (cutEdgeScan z.1 z.2) (starBoundaryChain A) =
      evalCutChain (cutEdgeGradient g) (starBoundaryChain A) := by
    simp only [evalCutChain,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro e he
    have hh := exteriorNeighbors_of_starBoundaryChain_nonzero A (Finsupp.mem_support_iff.mp he)
    rw [show cutEdgeScan z.1 z.2 e = cutEdgeGradient g e from
      hg _ _ hh.1 hh.2 (cutEdge_adjacent e)]
  rw [eval_starBoundaryChain_scan_of_mem A hz,eval_starBoundaryChain_gradient] at hEval
  omega

namespace LatticeWalkGraph

/-- The prior winding extraction in the original coordinates of any
anchor, not just at lattice zero. -/
theorem exists_surrounding_cycle_at {S : Set Site} {c : Site} {R : ℕ} (box : S ⊆ boxAround c R)
    (hc : c ∉ S) {a : Site} (p : latticeWalkGraph.Walk a a)
    (hp : ∀ z ∈ p.support, z ∈ S) (hn : scan p c.1 c.2 ≠ 0) :
    ∃ C : LatticeCycle, C.vertices ⊆ S ∧ C.Surrounds c := by
  obtain ⟨C,b,q,hq,hC,hTrace,hW⟩ := exists_winding_simple_trace p hp hn
  refine ⟨C,hC,fun h => hc (hC h),R,?_⟩
  let D := loop q
  have ht : D.trace = C.trace := (loop_trace q).trans hTrace.symm
  have cell (a : Site) (off : sitePoint a ∉ D.trace) :
      planarWinding D (sitePoint a) = scan q a.1 a.2 := by
    rw [planarWinding_eq_on_cell (C := PlaneCell.lower a.1 a.2) off
      (by simp [sitePoint,PlaneCell.region])]
    exact loop_scan q _ _
  have bound z (hz : z ∈ q.support) :
      (c.1-(R:ℤ) ≤ z.1 ∧ z.1 ≤ c.1+(R:ℤ)) ∧ (c.2-(R:ℤ) ≤ z.2 ∧ z.2 ≤ c.2+(R:ℤ)) := by
    have zz := box (hq z hz)
    rwa [boxAround_eq_prod] at zz
  intro z hz
  by_contra! out
  have out' : ¬((c.1-(R:ℤ) ≤ z.1 ∧ z.1 ≤ c.1+(R:ℤ)) ∧
      (c.2-(R:ℤ) ≤ z.2 ∧ z.2 ≤ c.2+(R:ℤ))) := by
    rwa [boxAround_eq_prod] at out
  have scan0 : scan q z.1 z.2 = 0 := by
    rcases (show z.1 < c.1-(R:ℤ) ∨ c.1+(R:ℤ) < z.1 ∨
      z.2 < c.2-(R:ℤ) ∨ c.2+(R:ℤ) < z.2 by omega) with left|right|down|up
    · exact scan_of_right q (fun a ha => left.trans_le (bound a ha).1.1)
    · rw [scan_of_left q (fun a ha => (bound a ha).1.2.trans right.le),sub_self]
    · exact scan_of_above q (fun a ha => down.trans_le (bound a ha).2.1)
    · exact scan_of_below q (fun a ha => (bound a ha).2.2.trans up.le)
  have hj : JoinedIn D.traceᶜ (sitePoint c) (sitePoint z) := ht.symm ▸ hz
  have e := (cell c hj.source_mem).symm.trans
    ((planarWinding_eq_of_joined hj).trans (cell z hj.target_mem))
  exact hW (e.trans scan0)

end LatticeWalkGraph

/-- All of a connected cluster, and all its nearest outside
neighbors, lie in the filled component of one true simple
surrounding circuit made only of these neighbors. -/
theorem exists_simple_exterior_neighborhood_cycle (A : Finset Site) {c : Site} {R : ℕ}
    (hc : c ∈ A) (hBox : (A : Set Site) ⊆ boxAround c R)
    (hConn : ∀ x ∈ A, Walk (A : Set Site) c x) :
    ∃ C : LatticeCycle, C.vertices ⊆ exteriorNeighbors (A : Set Site) ∧ C.Surrounds c ∧
      (A : Set Site) ⊆ C.inside c ∧ exteriorNeighbors (A : Set Site) ⊆ C.inside c ∪ C.vertices := by
  have hBox' : exteriorNeighbors (A : Set Site) ⊆ boxAround c (R+1) := by
    rintro x ⟨_,u,hu,huAdj⟩
    exact (latticeDist_triangle c u x).trans (Nat.add_le_add (hBox hu) (adjacent_latticeDist_le_one huAdj))
  obtain ⟨a,p,hp,hn⟩ := exists_exteriorNeighbors_nonzero_scan A hc
  obtain ⟨C,hC,hs⟩ := LatticeWalkGraph.exists_surrounding_cycle_at hBox' (fun h => h.1 hc) p hp hn
  have hDis : Disjoint (A : Set Site) C.vertices := Set.disjoint_left.mpr fun _ h h' => (hC h').1 h
  have hInside : (A : Set Site) ⊆ C.inside c := fun x hx =>
    C.inside_of_walk_disjoint_vertices (C.center_mem_inside hs.1) (hConn x hx) hDis
  refine ⟨C,hC,hs,hInside,?_⟩
  rintro x h
  by_cases hx : x ∈ C.inside c
  · exact Or.inl hx
  · obtain ⟨y,hy,hyx⟩ := h.2
    exact Or.inr (C.adjacent_leave_inside (hInside hy) hyx hx)

#print axioms exists_simple_exterior_neighborhood_cycle

end KiwiLean.R404.Triangular
