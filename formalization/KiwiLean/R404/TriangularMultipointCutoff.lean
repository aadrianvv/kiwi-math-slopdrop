import KiwiLean.R404.TriangularMultipointRerouting

/-! R404 PROOF §3: the exact event comparisons behind H and H_δ.
An exterior circle target is represented by its actual set of sites;
the comparison itself uses only literal paths, disjoint patch zones,
and open circuits whose relation to the target sets is specified.
There is no assertion about the probability of getting the circuits. -/

noncomputable section

open Set Relation Function MeasureTheory
open scoped Classical

namespace KiwiLean.R404.Triangular

theorem Walk.split_at_circuit {C : LatticeCycle} {c : Site} {U : Set Site} {x y : Site}
    (h : Walk U x y) (hx : x ∈ C.inside c) (hy : y ∉ C.inside c) :
    ∃ z ∈ C.vertices, Walk U x z ∧ Walk U z y := by
  obtain ⟨hxU,hp⟩ := h
  induction hp with
  | refl => exact (hy hx).elim
  | @tail a b hw he ih =>
    by_cases ha : a ∈ C.inside c
    · exact ⟨b,C.adjacent_leave_inside ha he.1 hy,⟨hxU,hw.tail he⟩,Walk.refl he.2⟩
    · obtain ⟨z,hz,h₁,h₂⟩ := ih ha
      exact ⟨z,hz,h₁,h₂.tail he.1 he.2⟩

/-- All marked sites lie in the same open component, and the component
does not reach the outer target F. -/
def PointCutoff {ι : Type*} (ω : Config) (x : ι → Site) (o : ι) (F : Set Site) : Prop :=
  (∀ i, Walk (openSites ω) (x o) (x i)) ∧ ¬OpenBetween ω {x o} F

/-- The nonlocal macroscopic event: all marked disks are connected to
the first disk, and the first disk is not connected to the outside of
the cutoff. Each walk is allowed in the whole plane. -/
def DiskCutoffProxy {ι : Type*} (ω : Config) (D : ι → Set Site) (o : ι) (F : Set Site) : Prop :=
  (∀ i, OpenBetween ω (D o) (D i)) ∧ ¬OpenBetween ω (D o) F

theorem measurableSet_pointCutoff {ι : Type*} [Countable ι] (x : ι → Site) (o : ι) (F : Set Site) :
    MeasurableSet {ω | PointCutoff ω x o F} := by
  have he : {ω | PointCutoff ω x o F} =
      (⋂ i, {ω | Walk (openSites ω) (x o) (x i)}) ∩ {ω | OpenBetween ω {x o} F}ᶜ := by
    ext ω
    simp [PointCutoff]
  rw [he]
  refine (MeasurableSet.iInter fun i => measurableSet_walk ?_ _ _).inter
    (measurableSet_openBetween _ _).compl
  intro z
  exact (measurableSet_singleton true).preimage (measurable_pi_apply z)

theorem measurableSet_diskCutoffProxy {ι : Type*} [Countable ι] (D : ι → Set Site) (o : ι) (F : Set Site) :
    MeasurableSet {ω | DiskCutoffProxy ω D o F} := by
  have he : {ω | DiskCutoffProxy ω D o F} =
      (⋂ i, {ω | OpenBetween ω (D o) (D i)}) ∩ {ω | OpenBetween ω (D o) F}ᶜ := by
    ext ω
    simp [DiskCutoffProxy]
  rw [he]
  exact (MeasurableSet.iInter fun i => measurableSet_openBetween _ _).inter
    (measurableSet_openBetween _ _).compl

namespace MultipointCircuits

variable {ι : Type*} (G : MultipointCircuits ι)

private theorem open_walk_center_rim {ω : Config} (hω : G.RimsOpen ω)
    {i : ι} (hCenter : G.center i ∈ G.inside i)
    (hArm : OpenBetween ω {G.center i} (G.zone i)ᶜ) {z : Site} (hz : z ∈ G.rim i) :
    Walk (openSites ω) (G.center i) z := by
  obtain ⟨x,hx,y,hy,hw⟩ := hArm
  have he : x = G.center i := Set.mem_singleton_iff.mp hx
  subst x
  obtain ⟨a,ha,h₁,_⟩ := hw.split_at_circuit hCenter (fun hh => hy (G.inside_subset i hh))
  exact h₁.trans (((G.contour i).walk_vertices ha hz).mono (hω i))

/-- If all small marked disks are strictly inside the open annular
circuits and each marked site reaches past its surrounding circuit,
the full joint point test including the exclusion of an outer
connection is exactly the macroscopic disk test. -/
theorem pointCutoff_iff_diskCutoffProxy {ω : Config} (hω : G.RimsOpen ω) {D : ι → Set Site}
    (hCenter : ∀ i, G.center i ∈ D i) (hD : ∀ i, D i ⊆ G.inside i)
    (hArm : ∀ i, OpenBetween ω {G.center i} (G.zone i)ᶜ)
    (o : ι) {F : Set Site} (hF : Disjoint F (G.zone o)) :
    PointCutoff ω G.center o F ↔ DiskCutoffProxy ω D o F := by
  have hC {i : ι} {z : Site} (hz : z ∈ G.rim i) : Walk (openSites ω) (G.center i) z :=
    G.open_walk_center_rim hω (hD i (hCenter i)) (hArm i) hz
  have hPairs (i : ι) :
      Walk (openSites ω) (G.center o) (G.center i) ↔ OpenBetween ω (D o) (D i) := by
    constructor
    · intro hw
      exact ⟨_,hCenter o,_,hCenter i,hw⟩
    · rintro ⟨x,hx,y,hy,hw⟩
      by_cases hi : o = i
      · subst i
        obtain ⟨z,hz,w,_,hw'⟩ := hArm o
        have hzo : z = G.center o := Set.mem_singleton_iff.mp hz
        subst z
        exact Walk.refl (show G.center o ∈ openSites ω from hw'.1)
      · have hyO : y ∉ G.inside o := fun h =>
          Set.disjoint_left.mp (G.zone_disjoint hi) (G.inside_subset o h) (G.inside_subset i (hD i hy))
        have hxI : x ∉ G.inside i := fun h =>
          Set.disjoint_left.mp (G.zone_disjoint hi) (G.inside_subset o (hD o hx)) (G.inside_subset i h)
        obtain ⟨a,ha,_,hay⟩ := hw.split_at_circuit (hD o hx) hyO
        obtain ⟨b,hb,hyb,_⟩ := hw.symm.split_at_circuit (hD i hy) hxI
        exact ((hC ha).trans (hay.trans hyb)).trans (hC hb).symm
  have hOuter : OpenBetween ω {G.center o} F ↔ OpenBetween ω (D o) F := by
    constructor
    · rintro ⟨x,hx,y,hy,hw⟩
      have he : x = G.center o := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨_,hCenter o,y,hy,hw⟩
    · rintro ⟨x,hx,y,hy,hw⟩
      have hyO : y ∉ G.inside o := fun hb => Set.disjoint_left.mp hF hy (G.inside_subset o hb)
      obtain ⟨a,ha,_,hay⟩ := hw.split_at_circuit (hD o hx) hyO
      exact ⟨_,Set.mem_singleton _,y,hy,(hC ha).trans hay⟩
  simp only [PointCutoff,DiskCutoffProxy,hPairs,hOuter]

/-- If all the common circuits instead fit inside their respective
small disks, agreement outside the strict interiors forces equality
of H_δ. This covers paths that may traverse other marked disks. -/
theorem diskCutoffProxy_congr_of_common_rims {ω ω' : Config}
    (hω : G.RimsOpen ω) (hω' : G.RimsOpen ω') (he : Set.EqOn ω ω' G.visible)
    {D : ι → Set Site} (hZones : ∀ i, G.zone i ⊆ D i)
    (hDis : Pairwise fun i j => Disjoint (D i) (D j))
    (o : ι) {F : Set Site} (hF : ∀ i, Disjoint F (G.zone i)) :
    DiskCutoffProxy ω D o F ↔ DiskCutoffProxy ω' D o F := by
  have hComp (i : ι) : G.Compatible (D i) := by
    apply G.compatible_of_disjoint_or_contains_rim
    intro j
    by_cases h : i = j
    · subst j
      exact Or.inr ((G.rim_subset i).trans (hZones i))
    · exact Or.inl ((hDis h).mono Subset.rfl (hZones j))
  have hCompF : G.Compatible F := G.compatible_of_disjoint_or_contains_rim (fun i => Or.inl (hF i))
  have hPair (i : ι) := G.openBetween_congr_of_agrees_visible (hComp o) (hComp i) hω hω' he
  have hOut := G.openBetween_congr_of_agrees_visible (hComp o) hCompF hω hω' he
  simp only [DiskCutoffProxy,hPair,hOut]

end MultipointCircuits

#print axioms Walk.split_at_circuit
#print axioms MultipointCircuits.pointCutoff_iff_diskCutoffProxy
#print axioms MultipointCircuits.diskCutoffProxy_congr_of_common_rims

end KiwiLean.R404.Triangular
