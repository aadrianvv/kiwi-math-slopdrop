import KiwiLean.R404.TriangularStarNeighborhoodCircuit
import KiwiLean.R404.TriangularAnnularTrialsHarris
import KiwiLean.R404.TriangularWiredCircuitFactorization

/-! R404: an inside-out search by flooding the closed sites with
the inner box wired closed. On success a simple open contour of
neighbors encloses every queried site. Its label is determined by
bits in its own filled component, so conditioning on the label
does not reveal any strict exterior color. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def wiredClosedSites (c : Site) (u : ℕ) (ω : Config) : Set Site :=
  boxAround c u ∪ {x | ω x = false}

def localWiredClosed (c : Site) (u L : ℕ) (ω : Config) : Set Site :=
  {y | Walk (wiredClosedSites c u ω ∩ boxAround c L) c y}

theorem localWiredClosed_subset_box (c : Site) (u L : ℕ) (ω : Config) :
    localWiredClosed c u L ω ⊆ boxAround c L :=
  fun _ h => (Walk.target_mem h).2

theorem innerBox_subset_localWiredClosed {c : Site} {u L : ℕ} (h : u ≤ L) (ω : Config) :
    boxAround c u ⊆ localWiredClosed c u L ω := by
  intro x hx
  have hc : c ∈ boxAround c u := by change latticeDist c c ≤ u; simp [latticeDist_self]
  exact (walk_boxAround hc hx).mono (show boxAround c u ⊆ wiredClosedSites c u ω ∩ boxAround c L from
    fun _ hz => ⟨Or.inl hz,(show latticeDist c _ ≤ u from hz).trans h⟩)

theorem localWiredClosed_connected {c : Site} {u L : ℕ} {ω : Config} {x : Site}
    (hx : x ∈ localWiredClosed c u L ω) : Walk (localWiredClosed c u L ω) c x :=
  ((show Walk (wiredClosedSites c u ω ∩ boxAround c L) c x from hx).restrict_of_component
    (V := localWiredClosed c u L ω) (fun _ hw => hw)).mono Set.inter_subset_right

def closedSearchStopped (c : Site) (u L : ℕ) (ω : Config) : Prop :=
  exteriorNeighbors (localWiredClosed c u L ω) ⊆ openSites ω

theorem closedSearchStopped_of_annular_open {c : Site} {u L : ℕ} (hL : 20 ≤ L) (hu : u ≤ L/4)
    {ω : Config} (C : AnnularCandidate c L) (hC : C.boundary ⊆ openSites ω) :
    closedSearchStopped c u L ω := by
  have hBox : boxAround c u ⊆ C.inside := fun _ h => C.inner_box_inside hL
    ((show latticeDist c _ ≤ u from h).trans hu)
  have hc : c ∈ C.inside := C.val.center_mem_inside C.property.1.1
  have hDis : Disjoint (wiredClosedSites c u ω ∩ boxAround c L) C.boundary := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    rcases hx.1 with hW | hW
    · exact Set.disjoint_left.mp (C.val.inside_disjoint_vertices c) (hBox hW) hb
    · exact Bool.false_ne_true (hW.symm.trans (hC hb))
  have hInside : localWiredClosed c u L ω ⊆ C.inside := fun _ hx =>
    C.val.inside_of_walk_disjoint_vertices hc hx hDis
  rintro x ⟨hn,x₀,hx₀,he⟩
  have hxB : x ∈ boxAround c L := by
    by_contra hb
    have hc' := C.val.adjacent_leave_inside (hInside hx₀) he
      (fun hh => hb (C.inside_subset_box hh))
    exact hb (C.boundary_subset_box hc')
  by_contra hOpen
  have hFalse : ω x = false := Bool.eq_false_of_not_eq_true hOpen
  exact hn ((show Walk (wiredClosedSites c u ω ∩ boxAround c L) c x₀ from hx₀).tail he
    ⟨Or.inr hFalse,hxB⟩)

/-- The selected geometry depends only on the discovered closed set,
including at configurations where no witness exists. -/
def NeighborhoodContour (A : Set Site) (c : Site) (C : LatticeCycle) : Prop :=
  C.vertices ⊆ exteriorNeighbors A ∧ C.Surrounds c ∧
    A ⊆ C.inside c ∧ exteriorNeighbors A ⊆ C.filled c

def chooseNeighborhoodContour (A : Set Site) (c : Site) : Option LatticeCycle :=
  if h : ∃ C, NeighborhoodContour A c C then some (Classical.choose h) else none

def inwardCircuitSearch (c : Site) (u L : ℕ) (ω : Config) : Option LatticeCycle :=
  if closedSearchStopped c u L ω then chooseNeighborhoodContour (localWiredClosed c u L ω) c else none

theorem exists_neighborhoodContour_localWiredClosed {c : Site} {u L : ℕ} (hu : u ≤ L) (ω : Config) :
    ∃ C, NeighborhoodContour (localWiredClosed c u L ω) c C := by
  let A := localWiredClosed c u L ω
  let hf : A.Finite := (finite_boxAround c L).subset (localWiredClosed_subset_box c u L ω)
  let B := hf.toFinset
  have hB : (B : Set Site) = A := hf.coe_toFinset
  have h0 : c ∈ A := innerBox_subset_localWiredClosed hu ω
    (show latticeDist c c ≤ u by simp [latticeDist_self])
  have hcB : c ∈ B := hf.mem_toFinset.mpr h0
  have hBoxB : (B : Set Site) ⊆ boxAround c L := by rw [hB]; exact localWiredClosed_subset_box c u L ω
  have hConnB (x : Site) (hx : x ∈ B) : Walk (B : Set Site) c x := by
    rw [hB]
    exact localWiredClosed_connected (hf.mem_toFinset.mp hx)
  obtain ⟨C,hC,hs,hi,hF⟩ := exists_simple_exterior_neighborhood_cycle B hcB hBoxB hConnB
  have hG : NeighborhoodContour (B : Set Site) c C := ⟨hC,hs,hi,hF⟩
  rw [hB] at hG
  exact ⟨C,hG⟩

theorem inwardCircuitSearch_isSome_of_annular_open {c : Site} {u L : ℕ} (hL : 20 ≤ L) (hu : u ≤ L/4)
    {ω : Config} (h : ω ∈ openSurroundingCircuit c L) :
    ∃ C, inwardCircuitSearch c u L ω = some C := by
  obtain ⟨C,hC⟩ := h
  have hS := closedSearchStopped_of_annular_open hL hu C hC
  have hFound := exists_neighborhoodContour_localWiredClosed (c := c) (show u ≤ L by omega) ω
  exact ⟨Classical.choose hFound,by rw [inwardCircuitSearch,ite_eq_left hS,chooseNeighborhoodContour,dite_eq_left hFound]⟩

theorem inwardCircuitSearch_some_spec {c : Site} {u L : ℕ} {ω : Config} {C : LatticeCycle}
    (hFound : inwardCircuitSearch c u L ω = some C) :
    closedSearchStopped c u L ω ∧ NeighborhoodContour (localWiredClosed c u L ω) c C := by
  by_cases h : closedSearchStopped c u L ω
  · rw [inwardCircuitSearch,ite_eq_left h,chooseNeighborhoodContour] at hFound
    split_ifs at hFound with hChoice
    · have he := Option.some.inj hFound
      exact ⟨h,he ▸ Classical.choose_spec hChoice⟩
  · rw [inwardCircuitSearch,ite_eq_right h] at hFound
    contradiction

private theorem localWiredClosed_eq_of_same_cluster_values {c : Site} {u L : ℕ} (hu : u ≤ L)
    {ω ω' : Config} (hStop : closedSearchStopped c u L ω)
    (he : Set.EqOn ω ω' (localWiredClosed c u L ω ∪ exteriorNeighbors (localWiredClosed c u L ω))) :
    localWiredClosed c u L ω = localWiredClosed c u L ω' := by
  apply Subset.antisymm
  · intro x hx
    have hw := (show Walk (wiredClosedSites c u ω ∩ boxAround c L) c x from hx).restrict_of_component
      (V := localWiredClosed c u L ω) (fun _ h => h)
    refine hw.mono ?_
    rintro y ⟨⟨hy,hyBox⟩,hyA⟩
    refine ⟨?_,hyBox⟩
    rcases hy with hy|hy
    · exact Or.inl hy
    · exact Or.inr ((he (Or.inl hyA)).symm.trans hy)
  · intro x hx
    obtain ⟨_,hw⟩ := hx
    have hc : c ∈ boxAround c u := by change latticeDist c c ≤ u; simp [latticeDist_self]
    induction hw with
    | refl => exact innerBox_subset_localWiredClosed hu ω hc
    | @tail a y hprev hstep ih =>
      by_contra hn
      have hyN : y ∈ exteriorNeighbors (localWiredClosed c u L ω) := ⟨hn,a,ih,hstep.1⟩
      have hy' : ω' y = true := (he (Or.inr hyN)).symm.trans (hStop hyN)
      rcases hstep.2.1 with hInner | hClosed
      · exact hn (innerBox_subset_localWiredClosed hu ω hInner)
      · exact Bool.false_ne_true (hClosed.symm.trans hy')

theorem inwardCircuitSearch_eq_some_of_agrees_filled {c : Site} {u L : ℕ} (hu : u ≤ L)
    {ω ω' : Config} {C : LatticeCycle} (hC : inwardCircuitSearch c u L ω = some C)
    (he : Set.EqOn ω ω' (C.filled c)) : inwardCircuitSearch c u L ω' = some C := by
  obtain ⟨hStop,hGeom⟩ := inwardCircuitSearch_some_spec hC
  have he' : Set.EqOn ω ω'
      (localWiredClosed c u L ω ∪ exteriorNeighbors (localWiredClosed c u L ω)) :=
    fun _ hx => he (hx.elim (fun h => Or.inl (hGeom.2.2.1 h)) (fun h => hGeom.2.2.2 h))
  have hArea := localWiredClosed_eq_of_same_cluster_values hu hStop he'
  have hStop' : closedSearchStopped c u L ω' := by
    intro x hx
    rw [← hArea] at hx
    exact (he' (Or.inr hx)).symm.trans (hStop hx)
  rw [inwardCircuitSearch,ite_eq_left hStop',← hArea]
  rwa [inwardCircuitSearch,ite_eq_left hStop] at hC

theorem inwardCircuitSearch_some_readsColors {c : Site} {u L : ℕ} (hu : u ≤ L) (C : LatticeCycle) :
    ReadsColors (C.filled c) {ω | inwardCircuitSearch c u L ω = some C} := by
  intro ω ω' he
  exact ⟨fun h => inwardCircuitSearch_eq_some_of_agrees_filled hu h he,
    fun h => inwardCircuitSearch_eq_some_of_agrees_filled hu h (fun _ hh => (he hh).symm)⟩

theorem inwardCircuitSearch_contour_open {c : Site} {u L : ℕ} {ω : Config} {C : LatticeCycle}
    (h : inwardCircuitSearch c u L ω = some C) : C.vertices ⊆ openSites ω := by
  obtain ⟨hs,hg⟩ := inwardCircuitSearch_some_spec h
  exact hg.1.trans hs

theorem inwardCircuitSearch_contour_filled_subset {c : Site} {u L : ℕ} {ω : Config} {C : LatticeCycle}
    (h : inwardCircuitSearch c u L ω = some C) : C.filled c ⊆ boxAround c (L+1) := by
  obtain ⟨_,hg⟩ := inwardCircuitSearch_some_spec h
  have hR : C.vertices ⊆ boxAround c (L+1) := by
    intro x hx
    obtain ⟨_,a,ha,hadj⟩ := hg.1 hx
    have hb : latticeDist c a ≤ L := localWiredClosed_subset_box c u L ω ha
    exact (latticeDist_triangle c a x).trans (Nat.add_le_add hb (adjacent_latticeDist_le_one hadj))
  exact union_subset (C.inside_subset_box_of_vertices hg.2.1 hR) hR

theorem localWiredClosed_agrees_on_box {c : Site} {u L : ℕ} {ω ω' : Config}
    (he : Set.EqOn ω ω' (boxAround c L)) :
    localWiredClosed c u L ω = localWiredClosed c u L ω' := by
  have hU : wiredClosedSites c u ω ∩ boxAround c L = wiredClosedSites c u ω' ∩ boxAround c L := by
    ext x
    constructor
    · rintro ⟨h,hh⟩
      rcases h with hu|h
      · exact ⟨Or.inl hu,hh⟩
      · exact ⟨Or.inr ((he hh).symm.trans h),hh⟩
    · rintro ⟨h,hh⟩
      rcases h with hu|h
      · exact ⟨Or.inl hu,hh⟩
      · exact ⟨Or.inr ((he hh).trans h),hh⟩
  simp only [localWiredClosed,hU]

theorem inwardCircuitSearch_agrees_on_box {c : Site} {u L : ℕ} {ω ω' : Config}
    (he : Set.EqOn ω ω' (boxAround c (L+1))) :
    inwardCircuitSearch c u L ω = inwardCircuitSearch c u L ω' := by
  have hBox : boxAround c L ⊆ boxAround c (L+1) :=
    fun _ h => (show latticeDist c _ ≤ L from h).trans (Nat.le_succ L)
  have heL : Set.EqOn ω ω' (boxAround c L) := fun _ h => he (hBox h)
  have hA := localWiredClosed_agrees_on_box (u := u) heL
  have hN : exteriorNeighbors (localWiredClosed c u L ω') ⊆ boxAround c (L+1) := by
    rintro x ⟨_,a,ha,hadj⟩
    exact (latticeDist_triangle c a x).trans
      (Nat.add_le_add (localWiredClosed_subset_box c u L ω' ha) (adjacent_latticeDist_le_one hadj))
  have hs : closedSearchStopped c u L ω ↔ closedSearchStopped c u L ω' := by
    unfold closedSearchStopped
    rw [hA]
    constructor
    · intro h x hx
      exact (he (hN hx)).symm.trans (h hx)
    · intro h x hx
      exact (he (hN hx)).trans (h hx)
  simp only [inwardCircuitSearch,hs,hA]

theorem inwardCircuitSearch_readsColors_label (c : Site) (u L : ℕ) (l : Option LatticeCycle) :
    ReadsColors (boxAround c (L+1)) {ω | inwardCircuitSearch c u L ω = l} := by
  intro ω ω' he
  simp only [mem_ofPred_eq,inwardCircuitSearch_agrees_on_box (u := u) he]

#print axioms inwardCircuitSearch_agrees_on_box

#print axioms inwardCircuitSearch_isSome_of_annular_open
#print axioms inwardCircuitSearch_some_readsColors
#print axioms inwardCircuitSearch_contour_filled_subset

end KiwiLean.R404.Triangular
