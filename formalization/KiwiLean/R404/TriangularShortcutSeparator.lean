import KiwiLean.R404.TriangularDifferentialWinding

/-! R404 SHORTCUTS §2. Failure of an in-box shortcut between two
open sources produces a true simple separator in the nearest
exterior neighbors of the first source component. The separator
meets every short connector and cannot stay small when both
sources also have long in-box open paths. -/

noncomputable section

open Set Relation Function SimpleGraph
open scoped Classical BigOperators

namespace KiwiLean.R404.Triangular
open PlaneCell

private theorem cutEdgeScan_hEdge (x y i j : ℤ) : cutEdgeScan x y (hEdge i j) = 0 := by
  simp only [cutEdgeScan,DartLoop.lowerRay,DartLoop.rise,DartLoop.mark,hEdge,cutEdgeStart,cutEdgeEnd]
  split_ifs <;> omega

private theorem cutEdgeScan_vEdge (x y i j : ℤ) :
    cutEdgeScan x y (vEdge i j) = DartLoop.mark (j = y ∧ i ≤ x) := by
  simp only [cutEdgeScan,DartLoop.lowerRay,DartLoop.rise,DartLoop.mark,vEdge,cutEdgeStart,cutEdgeEnd]
  split_ifs <;> omega

private theorem cutEdgeScan_dEdge (x y i j : ℤ) :
    cutEdgeScan x y (dEdge i j) = -DartLoop.mark (j = y ∧ i+1 ≤ x) := by
  simp only [cutEdgeScan,DartLoop.lowerRay,DartLoop.rise,DartLoop.mark,dEdge,cutEdgeStart,cutEdgeEnd]
  split_ifs <;> omega

private theorem eval_starLowerChain_scan (x y : ℤ) (z : Site) :
    evalCutChain (cutEdgeScan x y) (starLowerChain z) = -DartLoop.mark (z = (x,y)) := by
  rcases z with ⟨i,j⟩
  simp only [evalCutChain,starLowerChain,map_sub,Finsupp.linearCombination_single,one_smul,
    cutEdgeScan_hEdge,cutEdgeScan_vEdge,cutEdgeScan_dEdge,DartLoop.mark,Prod.mk.injEq]
  split_ifs <;> omega

private theorem eval_starUpperChain_scan (x y : ℤ) (z : Site) :
    evalCutChain (cutEdgeScan x y) (starUpperChain z) = 0 := by
  rcases z with ⟨i,j⟩
  simp [evalCutChain,starUpperChain,cutEdgeScan_hEdge,cutEdgeScan_vEdge,cutEdgeScan_dEdge]



private theorem eval_starBoundaryChain_scan_of_notLower (A : Finset Site) {z : Site}
    (hz : z ∉ starLowerOrigins A) :
    evalCutChain (cutEdgeScan z.1 z.2) (starBoundaryChain A) = 0 := by
  rcases z with ⟨x,y⟩
  simp only [starBoundaryChain,map_add,map_sum,eval_starLowerChain_scan,eval_starUpperChain_scan,
    Finset.sum_const_zero,add_zero,DartLoop.mark,neg_ite,neg_zero,Finset.sum_ite_eq',hz,ite_false]

private theorem not_mem_starLowerOrigins_of_no_neighbor (A : Finset Site) {y : Site}
    (hy : y ∉ A) (hn : y ∉ exteriorNeighbors (A : Set Site)) : y ∉ starLowerOrigins A := by
  rcases y with ⟨i,j⟩
  rw [mem_starLowerOrigins]
  rintro h
  rcases h with ha|ha|ha
  · exact hy ha
  · apply hn
    refine ⟨hy,(i,j+1),ha,adjacent_symm ?_⟩
    exact Or.inr (Or.inl ⟨rfl,by simp⟩)
  · apply hn
    refine ⟨hy,(i+1,j),ha,adjacent_symm ?_⟩
    exact Or.inl ⟨by simp,rfl⟩

private theorem exists_exteriorNeighbors_different_scan (A : Finset Site) {x y : Site}
    (hx : x ∈ A) (hy : y ∉ A) (hn : y ∉ exteriorNeighbors (A : Set Site)) :
    ∃ a : Site, ∃ p : latticeWalkGraph.Walk a a,
      (∀ u ∈ p.support, u ∈ exteriorNeighbors (A : Set Site)) ∧ LatticeWalkGraph.differenceScan p x y ≠ 0 := by
  by_contra hb
  have hh (a : Site) (p : latticeWalkGraph.Walk a a)
      (hp : ∀ u ∈ p.support, u ∈ exteriorNeighbors (A : Set Site)) :
      LatticeWalkGraph.differenceScan p x y = 0 := by
    by_contra h
    exact hb ⟨a,p,hp,h⟩
  obtain ⟨g,hg⟩ := LatticeWalkGraph.exists_potential_if_no_differential_winding_walk
    (exteriorNeighbors (A : Set Site)) x y hh
  have hEval :
      evalCutChain (fun e => cutEdgeScan x.1 x.2 e-cutEdgeScan y.1 y.2 e) (starBoundaryChain A) =
      evalCutChain (cutEdgeGradient g) (starBoundaryChain A) := by
    simp only [evalCutChain,Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro e he
    have H := exteriorNeighbors_of_starBoundaryChain_nonzero A (Finsupp.mem_support_iff.mp he)
    rw [show cutEdgeScan x.1 x.2 e-cutEdgeScan y.1 y.2 e = cutEdgeGradient g e from
      hg _ _ H.1 H.2 (cutEdge_adjacent e)]
  have he :
      evalCutChain (fun e => cutEdgeScan x.1 x.2 e-cutEdgeScan y.1 y.2 e) (starBoundaryChain A) =
      evalCutChain (cutEdgeScan x.1 x.2) (starBoundaryChain A) -
      evalCutChain (cutEdgeScan y.1 y.2) (starBoundaryChain A) := by
    simp only [evalCutChain,Finsupp.linearCombination_apply,Finsupp.sum,smul_sub,Finset.sum_sub_distrib]
  rw [he,eval_starBoundaryChain_scan_of_mem A hx,
    eval_starBoundaryChain_scan_of_notLower A (not_mem_starLowerOrigins_of_no_neighbor A hy hn),
    eval_starBoundaryChain_gradient] at hEval
  omega

namespace LatticeWalkGraph

private theorem scan_eq_of_inside {C : LatticeCycle} {b : Site} (q : latticeWalkGraph.Walk b b)
    (ht : C.trace = trace q) {x y : Site} (h : y ∈ C.inside x) :
    scan q x.1 x.2 = scan q y.1 y.2 := by
  let D := loop q
  have hh : D.trace = C.trace := (loop_trace q).trans ht.symm
  have hJ : JoinedIn D.traceᶜ (sitePoint x) (sitePoint y) := hh.symm ▸ h
  have hCell (z : Site) (off : sitePoint z ∉ D.trace) :
      planarWinding D (sitePoint z) = scan q z.1 z.2 := by
    rw [planarWinding_eq_on_cell (C := PlaneCell.lower z.1 z.2) off
      (by simp [sitePoint,PlaneCell.region])]
    exact loop_scan q _ _
  exact (hCell x hJ.source_mem).symm.trans ((planarWinding_eq_of_joined hJ).trans (hCell y hJ.target_mem))

private theorem scan_zero_of_outside_support_box {b c z : Site} {t : ℕ}
    (q : latticeWalkGraph.Walk b b) (h : ∀ u ∈ q.support, u ∈ boxAround c t)
    (hz : z ∉ boxAround c t) : scan q z.1 z.2 = 0 := by
  have hb (u : Site) (hu : u ∈ q.support) :
      (c.1-(t:ℤ) ≤ u.1 ∧ u.1 ≤ c.1+(t:ℤ)) ∧ (c.2-(t:ℤ) ≤ u.2 ∧ u.2 ≤ c.2+(t:ℤ)) := by
    have H := h u hu
    rwa [boxAround_eq_prod] at H
  have ho : ¬((c.1-(t:ℤ) ≤ z.1 ∧ z.1 ≤ c.1+(t:ℤ)) ∧
      (c.2-(t:ℤ) ≤ z.2 ∧ z.2 ≤ c.2+(t:ℤ))) := by
    rwa [boxAround_eq_prod] at hz
  rcases (show z.1 < c.1-(t:ℤ) ∨ c.1+(t:ℤ) < z.1 ∨
      z.2 < c.2-(t:ℤ) ∨ c.2+(t:ℤ) < z.2 by omega) with left|right|down|up
  · exact scan_of_right q (fun a ha => left.trans_le (hb a ha).1.1)
  · rw [scan_of_left q (fun a ha => (hb a ha).1.2.trans right.le),sub_self]
  · exact scan_of_above q (fun a ha => down.trans_le (hb a ha).2.1)
  · exact scan_of_below q (fun a ha => (hb a ha).2.2.trans up.le)

end LatticeWalkGraph

private theorem exteriorNeighbors_of_local_open_component {ω : Config} {V : Set Site} (hV : V.Finite)
    {x y : Site} (hx : x ∈ openSites ω ∩ V) (hy : y ∈ openSites ω ∩ V)
    (hNo : ¬Walk (openSites ω ∩ V) x y) :
    ∃ A : Finset Site, x ∈ A ∧ y ∉ A ∧ y ∉ exteriorNeighbors (A : Set Site) ∧
      ∀ a ∈ exteriorNeighbors (A : Set Site), a ∈ V → ω a = false := by
  let E := {a | Walk (openSites ω ∩ V) x a}
  have hE : E.Finite := hV.subset fun _ hw => (Walk.target_mem hw).2
  let A := hE.toFinset
  have hA : (A : Set Site) = E := hE.coe_toFinset
  have fromA (u : Site) (hu : u ∈ (A : Set Site)) : Walk (openSites ω ∩ V) x u := by
    have h : u ∈ E := hA ▸ hu
    exact h
  have toA (u : Site) (hu : Walk (openSites ω ∩ V) x u) : u ∈ (A : Set Site) :=
    hA.symm ▸ (show u ∈ E from hu)
  refine ⟨A,toA x (Walk.refl hx),fun h => hNo (fromA y h),?_,?_⟩
  · rintro ⟨_,u,hu,huAdj⟩
    exact hNo ((fromA u hu).tail huAdj hy)
  · rintro a ⟨ha,u,hu,huAdj⟩ haV
    by_contra hn
    have haOpen : a ∈ openSites ω := by change ω a = true; cases h : ω a <;> simp_all
    exact ha (toA a ((fromA u hu).tail huAdj ⟨haOpen,haV⟩))

/-- The actual square-lattice-coordinate box separator used in the
six-arm shortcut argument. Both open witnesses are paths in the
same box. The resulting simple circuit separates the two sites,
meets the small box containing them, extends beyond the far
radius, and every circuit site inside the big box is genuinely
closed in the original configuration. -/
theorem exists_shortcut_separator_crossing_annulus {ω : Config} {c x y x' y' : Site} {r t T : ℕ}
    (hx : x ∈ boxAround c r) (hy : y ∈ boxAround c r)
    (hX : Walk (openSites ω ∩ boxAround c T) x x')
    (hY : Walk (openSites ω ∩ boxAround c T) y y')
    (hx' : x' ∉ boxAround c t) (hy' : y' ∉ boxAround c t)
    (hNo : ¬Walk (openSites ω ∩ boxAround c T) x y) :
    ∃ C : LatticeCycle, y ∉ C.inside x ∧
      (C.vertices ∩ boxAround c r).Nonempty ∧
      (C.vertices ∩ (boxAround c t)ᶜ).Nonempty ∧
      ∀ a ∈ C.vertices, a ∈ boxAround c T → ω a = false := by
  obtain ⟨A,hxA,hyA,hyN,hClosed⟩ := exteriorNeighbors_of_local_open_component (finite_boxAround c T) hX.1 hY.1 hNo
  obtain ⟨a,p,hp,hn⟩ := exists_exteriorNeighbors_different_scan A hxA hyA hyN
  obtain ⟨C,b,q,_,hC,hTrace,hSupport,hDiff⟩ :=
    LatticeWalkGraph.exists_differential_winding_simple_trace p hp hn
  have hxC : x ∉ C.vertices := fun h => (hC h).1 hxA
  have hyC : y ∉ C.vertices := fun h => hyN (hC h)
  have hSep : y ∉ C.inside x := fun h => hDiff (sub_eq_zero.mpr (LatticeWalkGraph.scan_eq_of_inside q hTrace h))
  have hs : ∀ a ∈ C.vertices, a ∈ boxAround c T → ω a = false := fun a ha => hClosed a (hC ha)
  refine ⟨C,hSep,?_,?_,hs⟩
  · by_contra hn
    have hd : Disjoint (boxAround c r) C.vertices := Set.disjoint_left.mpr fun a ha hb => hn ⟨a,hb,ha⟩
    exact hSep (C.inside_of_walk_disjoint_vertices (C.center_mem_inside hxC) (walk_boxAround hx hy) hd)
  · by_contra hn
    have hq : ∀ a ∈ q.support, a ∈ boxAround c t := fun a ha => by
      by_contra h
      exact hn ⟨a,(hSupport a).mp ha,h⟩
    have hDis : Disjoint (openSites ω ∩ boxAround c T) C.vertices := by
      exact Set.disjoint_left.mpr fun a ha hb => Bool.false_ne_true ((hs a hb ha.2).symm.trans ha.1)
    have hX' := C.inside_of_walk_disjoint_vertices (C.center_mem_inside hxC) hX hDis
    have hY' := C.inside_of_walk_disjoint_vertices (C.center_mem_inside hyC) hY hDis
    have h₁ := (LatticeWalkGraph.scan_eq_of_inside q hTrace hX').trans
      (LatticeWalkGraph.scan_zero_of_outside_support_box q hq hx')
    have h₂ := (LatticeWalkGraph.scan_eq_of_inside q hTrace hY').trans
      (LatticeWalkGraph.scan_zero_of_outside_support_box q hq hy')
    exact hDiff (sub_eq_zero.mpr (h₁.trans h₂.symm))

#print axioms exists_shortcut_separator_crossing_annulus

end KiwiLean.R404.Triangular
