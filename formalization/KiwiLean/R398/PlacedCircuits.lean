import KiwiLean.R398.RSWNoInputComplete

/-! Exact translation of surrounding finite lattice circuits and
of the native ordinary critical annular search probability. -/

namespace KiwiLean.R404.Triangular

open Set Function MeasureTheory
open scoped ENNReal Classical
noncomputable section

def slidePlane (c : Site) (z : Plane) : Plane := sitePoint c+z

theorem continuous_slidePlane (c : Site) : Continuous (slidePlane c) := continuous_const.add continuous_id

theorem slidePlane_injective (c : Site) : Injective (slidePlane c) := fun _ _ h => add_left_cancel h

theorem slidePlane_sitePoint (c x : Site) : slidePlane c (sitePoint x) = sitePoint (c+x) := by
  apply Prod.ext <;> simp [slidePlane,sitePoint]

theorem slidePlane_neg (c : Site) (z : Plane) : slidePlane (-c) (slidePlane c z) = z := by
  apply Prod.ext <;> simp [slidePlane,sitePoint]

theorem slidePlane_edgePoint (c x y : Site) (t : ℝ) :
    slidePlane c (edgePoint x y t) = edgePoint (c+x) (c+y) t := by
  apply Prod.ext <;> simp [slidePlane,sitePoint,edgePoint] <;> ring

namespace LatticeCycle

def shift (C : LatticeCycle) (c : Site) : LatticeCycle where
  order := C.order
  vertex i := c+C.vertex i
  closes := by rw [C.closes]
  simple := fun _ _ h => C.simple (add_left_cancel h)
  edge i := (adjacent_add_left_iff c _ _).mpr (C.edge i)

theorem shift_mem_vertices_iff (C : LatticeCycle) (c x : Site) :
    c+x ∈ (C.shift c).vertices ↔ x ∈ C.vertices := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,add_left_cancel hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl⟩

private theorem mem_trace_iff_path (C : LatticeCycle) (z : Plane) :
    z ∈ C.trace ↔ ∃ i : Fin (C.order+1), z ∈ edgeImage (C.vertex i.castSucc) (C.vertex i.succ) := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := mem_iUnion.mp h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e.property
    have hh := congrArg (fun w : Site×Site => edgeImage w.1 w.2) hi
    exact ⟨i,hh.symm ▸ he⟩
  · rintro ⟨i,hi⟩
    exact mem_iUnion.mpr ⟨⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,hi⟩

theorem shift_mem_trace_iff (C : LatticeCycle) (c : Site) (z : Plane) :
    slidePlane c z ∈ (C.shift c).trace ↔ z ∈ C.trace := by
  rw [mem_trace_iff_path,mem_trace_iff_path]
  constructor
  · rintro ⟨i,t,ht,h⟩
    have hh : slidePlane c z = edgePoint (c+C.vertex i.castSucc) (c+C.vertex i.succ) t := h
    rw [← slidePlane_edgePoint] at hh
    exact ⟨i,t,ht,slidePlane_injective c hh⟩
  · rintro ⟨i,t,ht,rfl⟩
    exact ⟨i,t,ht,(slidePlane_edgePoint c _ _ _)⟩

theorem shift_mem_inside_iff (C : LatticeCycle) (c center x : Site) :
    c+x ∈ (C.shift c).inside (c+center) ↔ x ∈ C.inside center := by
  constructor
  · intro h
    change JoinedIn (C.shift c).traceᶜ (sitePoint (c+center)) (sitePoint (c+x)) at h
    change JoinedIn C.traceᶜ (sitePoint center) (sitePoint x)
    have H := (JoinedIn.map h (continuous_slidePlane (-c)).continuousOn).mono
      (show slidePlane (-c) '' (C.shift c).traceᶜ ⊆ C.traceᶜ from by
        rintro z ⟨y,hy,rfl⟩ hz
        have e : slidePlane c (slidePlane (-c) y) = y := by simpa only [neg_neg] using slidePlane_neg (-c) y
        exact hy (e ▸ (C.shift_mem_trace_iff c _).mpr hz))
    simpa only [slidePlane_sitePoint,neg_add_cancel_left] using H
  · intro h
    change JoinedIn C.traceᶜ (sitePoint center) (sitePoint x) at h
    change JoinedIn (C.shift c).traceᶜ (sitePoint (c+center)) (sitePoint (c+x))
    have H := (JoinedIn.map h (continuous_slidePlane c).continuousOn).mono
      (show slidePlane c '' C.traceᶜ ⊆ (C.shift c).traceᶜ from by
        rintro z ⟨y,hy,rfl⟩ hz
        exact hy ((C.shift_mem_trace_iff c _).mp hz))
    simpa only [slidePlane_sitePoint] using H

theorem shift_surrounds (C : LatticeCycle) (c : Site) {z : Site} (h : C.Surrounds z) :
    (C.shift c).Surrounds (c+z) := by
  obtain ⟨h0,R,hR⟩ := h
  refine ⟨fun hz => h0 ((C.shift_mem_vertices_iff c z).mp hz),R,?_⟩
  intro x hx
  let y := -c+x
  have eq : c+y=x := by dsimp [y]; abel
  have H := hR ((C.shift_mem_inside_iff c z y).mp (eq.symm ▸ hx))
  change latticeDist (c+z) x ≤ R
  rwa [← eq,latticeDist_add_left]

theorem vertices_connected (C : LatticeCycle) {x y : Site} (hx : x ∈ C.vertices) (hy : y ∈ C.vertices) :
    Walk C.vertices x y := walk_between_finitePath_vertices C.vertex C.edge hx hy

/-- If an actual graph path goes from the inside to the outside of
a circuit, an actual vertex of that circuit is reachable on the path. -/
theorem meets_of_inside_out {C : LatticeCycle} {V : Set Site} {z x y : Site}
    (p : Walk V x y) (hx : x ∈ C.inside z) (hy : y ∉ C.inside z) :
    ∃ a ∈ C.vertices, Walk V x a := by
  by_contra! h
  let W : Set Site := {a | Walk V x a}
  have hw : Walk (V ∩ W) x y := p.restrict_of_component (fun _ hw => hw)
  have hd : Disjoint (V ∩ W) C.vertices := Set.disjoint_left.mpr fun a ha hc => h a hc ha.2
  exact hy (C.inside_of_walk_disjoint_vertices hx hw hd)

end LatticeCycle

namespace AnnularCandidate

def shift {center : Site} {t : ℕ} (C : AnnularCandidate center t) (c : Site) :
    AnnularCandidate (c+center) t := by
  refine ⟨C.val.shift c,C.val.shift_surrounds c C.property.1,?_⟩
  intro x hx
  let y := -c+x
  have eq : c+y=x := by dsimp [y]; abel
  have hy : y ∈ C.boundary := (C.val.shift_mem_vertices_iff c y).mp (eq.symm ▸ hx)
  change t/2 ≤ latticeDist (c+center) x ∧ latticeDist (c+center) x ≤ t
  rw [← eq,latticeDist_add_left]
  exact C.property.2 y hy

theorem shift_isOpen {center : Site} {t : ℕ} (C : AnnularCandidate center t) (c : Site)
    {ω : Config} (h : C.IsOpen (shiftConfig c ω)) : (C.shift c).IsOpen ω := by
  intro x hx
  let y := -c+x
  have eq : c+y=x := by dsimp [y]; abel
  have hy : y ∈ C.boundary := (C.val.shift_mem_vertices_iff c y).mp (eq.symm ▸ hx)
  have H : ω (c+y) = true := h hy
  rwa [eq] at H

end AnnularCandidate
end
end KiwiLean.R404.Triangular

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

def centeredTrialSuccess (c : Site) (n : ℕ) : Set Config :=
  {ω | ∃ C : AnnularCandidate c n, C.IsOpen ω}

theorem AnnularSearchRSW.centered_lower {p : ℝ} (rs : AnnularSearchRSW p)
    (c : Site) {n : ℕ} (hn : 20 ≤ n) : p ≤ (siteLaw critical).real (centeredTrialSuccess c n) := by
  have h := (rs.lower n hn).trans
    ((measurePreserving_shiftConfig critical c).measureReal_preimage
      ((trialSuccess_local n).measurableSet (finite_boxAround 0 n)).nullMeasurableSet).symm.le
  exact h.trans (measureReal_mono (by
    rintro ω ⟨C,hC⟩
    let P (z : Site) : Prop := ∃ C : AnnularCandidate z n, C.IsOpen ω
    exact (congrArg P (add_zero c)).mp ⟨C.shift c,C.shift_isOpen c hC⟩))

theorem critical_centered_annularSearch :
    ∃ p : ℝ, 0 < p ∧ ∀ (c : Site) (n : ℕ), 20 ≤ n → p ≤ (siteLaw critical).real (centeredTrialSuccess c n) := by
  obtain ⟨_,rs⟩ := critical_stripRSW
  obtain ⟨p,hp⟩ := rs.annularSearch
  exact ⟨p,hp.pos,fun c n hn => hp.centered_lower c hn⟩

#print axioms KiwiLean.R404.Triangular.LatticeCycle.meets_of_inside_out
#print axioms critical_centered_annularSearch

end
end KiwiLean.R398.Arm

