import KiwiLean.R404.TriangularRepresentativeAttachment

/-! R404: the four orientations in the arm-to-crosscut argument
transport actual straight contours, oriented grid boxes, walks and
the homogeneous Bernoulli law. The circuit selector itself need
not be equivariant, since its fixed scores can break ties. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404.Triangular

def orientPlane (swap turn : Bool) (x : Plane) : Plane :=
  let y := if swap = true then (x.2,x.1) else x
  if turn = true then -y else y

theorem continuous_orientPlane (swap turn : Bool) : Continuous (orientPlane swap turn) := by
  cases swap <;> cases turn
  · exact continuous_id
  · exact continuous_id.neg
  · exact continuous_snd.prodMk continuous_fst
  · exact (continuous_snd.prodMk continuous_fst).neg

theorem orientPlane_involutive (swap turn : Bool) : Involutive (orientPlane swap turn) := by
  intro x
  cases swap <;> cases turn <;> simp [orientPlane]

theorem orientPlane_sitePoint (swap turn : Bool) (x : Site) :
    orientPlane swap turn (sitePoint x) = sitePoint (orientSite swap turn x) := by
  cases swap <;> cases turn <;> ext <;> simp [orientPlane,orientSite,sitePoint]

theorem orientPlane_edgePoint (swap turn : Bool) (a b : Site) (t : ℝ) :
    orientPlane swap turn (edgePoint a b t) = edgePoint (orientSite swap turn a) (orientSite swap turn b) t := by
  cases swap <;> cases turn <;> ext <;> simp [orientPlane,orientSite,edgePoint] <;> ring

theorem orientSite_sub (swap turn : Bool) (x y : Site) :
    orientSite swap turn (x-y) = orientSite swap turn x-orientSite swap turn y := by
  cases swap <;> cases turn <;> ext <;> simp [orientSite] <;> ring

theorem latticeDist_orientSite (swap turn : Bool) (x y : Site) :
    latticeDist (orientSite swap turn x) (orientSite swap turn y) = latticeDist x y := by
  unfold latticeDist
  rw [← orientSite_sub,siteRadius_orientSite]

theorem orientSite_gridCenter (swap turn : Bool) (t : ℕ) (x : Site) :
    orientSite swap turn (gridCenter t x) = gridCenter t (orientSite swap turn x) := by
  cases swap <;> cases turn <;> ext <;> simp [orientSite,gridCenter]

def orientConfig (swap turn : Bool) (ω : Config) : Config := fun x => ω (orientSite swap turn x)

theorem measurePreserving_orientConfig (swap turn : Bool) (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (orientConfig swap turn) (siteLaw p) (siteLaw p) := by
  let e : Site ≃ Site := ⟨orientSite swap turn,orientSite swap turn,
    orientSite_involutive swap turn,orientSite_involutive swap turn⟩
  refine ⟨Measurable.of_eval (fun x => measurable_pi_apply (orientSite swap turn x)),?_⟩
  have heF : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e) : Config → Config) =
      orientConfig swap turn := by
    funext ω x
    let y := orientSite swap turn x
    have he : e y = x := orientSite_involutive swap turn x
    change MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e ω x = ω y
    exact (congrArg (MeasurableEquiv.piCongrLeft (fun _ : Site => Bool) e ω) he).symm.trans
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Site => Bool) e ω y)
  rw [← heF]
  exact Measure.infinitePi_map_piCongrLeft
    (μ := fun _ : Site => bernoulliMeasure true false p) e

theorem Walk.orient_of_mapsTo {U V : Set Site} {x y : Site} (h : Walk U x y) (swap turn : Bool)
    (hUV : Set.MapsTo (orientSite swap turn) U V) :
    Walk V (orientSite swap turn x) (orientSite swap turn y) :=
  ⟨hUV h.1,ReflTransGen.lift (orientSite swap turn)
    (fun _ _ he => ⟨adjacent_orientSite he.1 swap turn,hUV he.2⟩) _ _ h.2⟩

theorem originCluster_orientConfig_iff (swap turn : Bool) {ω : Config} {x : Site} :
    x ∈ originCluster (orientConfig swap turn ω) ↔ orientSite swap turn x ∈ originCluster ω := by
  rw [mem_originCluster_iff_walk,mem_originCluster_iff_walk]
  constructor
  · intro h
    simpa only [orientSite_zero] using h.orient_of_mapsTo swap turn
      (show Set.MapsTo _ (openSites (orientConfig swap turn ω)) (openSites ω) from fun _ hz => hz)
  · intro h
    suffices hw : Walk (openSites (orientConfig swap turn ω)) (orientSite swap turn 0)
        (orientSite swap turn (orientSite swap turn x)) by
      simpa only [orientSite_zero,orientSite_involutive swap turn x] using hw
    apply h.orient_of_mapsTo swap turn
    intro z hz
    change ω (orientSite swap turn (orientSite swap turn z)) = true
    rw [orientSite_involutive]
    exact hz


theorem clusterRadius_orientConfig (swap turn : Bool) (ω : Config) :
    clusterRadius (orientConfig swap turn ω) = clusterRadius ω := by
  apply le_antisymm
  · unfold clusterRadius
    apply iSup_le
    intro x
    by_cases h : x ∈ originCluster (orientConfig swap turn ω)
    · rw [ite_eq_left h,← siteRadius_orientSite swap turn x]
      exact siteRadius_le_clusterRadius ((originCluster_orientConfig_iff swap turn).mp h)
    · simp [h]
  · unfold clusterRadius
    apply iSup_le
    intro x
    by_cases h : x ∈ originCluster ω
    · have h' : orientSite swap turn x ∈ originCluster (orientConfig swap turn ω) :=
        (originCluster_orientConfig_iff swap turn).mpr ((orientSite_involutive swap turn x).symm ▸ h)
      rw [ite_eq_left h,← siteRadius_orientSite swap turn x]
      exact siteRadius_le_clusterRadius h'
    · simp [h]

namespace LatticeCycle

def orient (C : LatticeCycle) (swap turn : Bool) : LatticeCycle where
  order := C.order
  vertex := orientSite swap turn ∘ C.vertex
  closes := by simp only [Function.comp_apply,C.closes]
  simple := fun _ _ h => C.simple ((orientSite_involutive swap turn).injective h)
  edge := fun i => adjacent_orientSite (C.edge i) swap turn

theorem orient_mem_vertices_iff (C : LatticeCycle) (swap turn : Bool) (x : Site) :
    orientSite swap turn x ∈ (C.orient swap turn).vertices ↔ x ∈ C.vertices := by
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,(orientSite_involutive swap turn).injective hi⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,rfl⟩

theorem orient_mem_trace_iff (C : LatticeCycle) (swap turn : Bool) (x : Plane) :
    orientPlane swap turn x ∈ (C.orient swap turn).trace ↔ x ∈ C.trace := by
  constructor
  · intro hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e.property
    have hh : edgeImage e.val.1 e.val.2 =
        edgeImage (orientSite swap turn (C.vertex i.castSucc)) (orientSite swap turn (C.vertex i.succ)) := by
      change _ = edgeImage ((C.orient swap turn).vertex i.castSucc) ((C.orient swap turn).vertex i.succ)
      rw [← hi]
    rw [hh] at he
    obtain ⟨t,ht,hte⟩ := he
    rw [← orientPlane_edgePoint] at hte
    have heM : (C.vertex i.castSucc,C.vertex i.succ) ∈ C.edges :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact mem_iUnion.mpr ⟨⟨_,heM⟩,⟨t,ht,(orientPlane_involutive swap turn).injective hte⟩⟩
  · intro hx
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp e.property
    have hh : edgeImage e.val.1 e.val.2 = edgeImage (C.vertex i.castSucc) (C.vertex i.succ) := by rw [← hi]
    rw [hh] at he
    obtain ⟨t,ht,hte⟩ := he
    have heM : ((C.orient swap turn).vertex i.castSucc,(C.orient swap turn).vertex i.succ) ∈
        (C.orient swap turn).edges := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact mem_iUnion.mpr ⟨⟨_,heM⟩,⟨t,ht,(congrArg (orientPlane swap turn) hte).trans
      (orientPlane_edgePoint ..)⟩⟩

theorem orient_mem_inside_iff (C : LatticeCycle) (swap turn : Bool) (center x : Site) :
    orientSite swap turn x ∈ (C.orient swap turn).inside (orientSite swap turn center) ↔
      x ∈ C.inside center := by
  constructor
  · intro h
    change JoinedIn (C.orient swap turn).traceᶜ (sitePoint (orientSite swap turn center))
      (sitePoint (orientSite swap turn x)) at h
    change JoinedIn C.traceᶜ (sitePoint center) (sitePoint x)
    have h' := (JoinedIn.map h (continuous_orientPlane swap turn).continuousOn).mono
      (show orientPlane swap turn '' (C.orient swap turn).traceᶜ ⊆ C.traceᶜ from by
        rintro z ⟨z',hz',rfl⟩ ht
        have hh := (C.orient_mem_trace_iff swap turn _).mpr ht
        exact hz' (by simpa only [orientPlane_involutive swap turn z'] using hh))
    simpa only [orientPlane_sitePoint,orientSite_involutive swap turn center,orientSite_involutive swap turn x] using h'
  · intro h
    change JoinedIn C.traceᶜ (sitePoint center) (sitePoint x) at h
    change JoinedIn (C.orient swap turn).traceᶜ (sitePoint (orientSite swap turn center))
      (sitePoint (orientSite swap turn x))
    have h' := (JoinedIn.map h (continuous_orientPlane swap turn).continuousOn).mono
      (show orientPlane swap turn '' C.traceᶜ ⊆ (C.orient swap turn).traceᶜ from by
        rintro z ⟨z',hz',rfl⟩ ht
        exact hz' ((C.orient_mem_trace_iff swap turn z').mp ht))
    simpa only [orientPlane_sitePoint] using h'

theorem orient_surrounds (C : LatticeCycle) (swap turn : Bool) (center : Site)
    (h : C.Surrounds center) : (C.orient swap turn).Surrounds (orientSite swap turn center) := by
  obtain ⟨hC,B,hB⟩ := h
  refine ⟨fun h => hC ((C.orient_mem_vertices_iff swap turn center).mp h),B,?_⟩
  intro x hx
  let y := orientSite swap turn x
  have he : orientSite swap turn y = x := orientSite_involutive swap turn x
  have hy : y ∈ C.inside center :=
    (C.orient_mem_inside_iff swap turn center y).mp (he.symm ▸ hx)
  have hh : latticeDist center y ≤ B := hB hy
  exact show latticeDist (orientSite swap turn center) x ≤ B by
    simpa only [he,latticeDist_orientSite] using
      (show latticeDist (orientSite swap turn center) (orientSite swap turn y) ≤ B by rwa [latticeDist_orientSite])

end LatticeCycle

def AnnularCandidate.orient {center : Site} {t : ℕ} (C : AnnularCandidate center t)
    (swap turn : Bool) : AnnularCandidate (orientSite swap turn center) t := by
  refine ⟨C.val.orient swap turn,C.val.orient_surrounds swap turn center C.property.1,?_⟩
  intro x hx
  let y := orientSite swap turn x
  have he : orientSite swap turn y = x := orientSite_involutive swap turn x
  have hy : y ∈ C.boundary := (C.val.orient_mem_vertices_iff swap turn y).mp (he.symm ▸ hx)
  have hD := C.property.2 y hy
  change t/2 ≤ latticeDist (orientSite swap turn center) x ∧
    latticeDist (orientSite swap turn center) x ≤ t
  rw [← he,latticeDist_orientSite]
  exact hD

def gridBoxOrient {R t : ℕ} (swap turn : Bool) (b : GridBox R t) : GridBox R t := by
  refine ⟨orientSite swap turn b.val,?_⟩
  intro x hx
  let y := orientSite swap turn x
  have he : orientSite swap turn y = x := orientSite_involutive swap turn x
  have hy : y ∈ boxAround (gridCenter t b.val) t := by
    change latticeDist (gridCenter t (orientSite swap turn b.val)) x ≤ t at hx
    rw [← orientSite_gridCenter,← he,latticeDist_orientSite] at hx
    exact hx
  have hh := b.property y hy
  simpa only [y,siteRadius_orientSite] using hh

theorem gridBoxOrient_injective {R t : ℕ} (swap turn : Bool) :
    Injective (gridBoxOrient (R := R) (t := t) swap turn) :=
  fun _ _ h => Subtype.ext ((orientSite_involutive swap turn).injective (congrArg Subtype.val h))

#print axioms measurePreserving_orientConfig
#print axioms originCluster_orientConfig_iff
#print axioms LatticeCycle.orient_mem_inside_iff
#print axioms AnnularCandidate.orient

end KiwiLean.R404.Triangular
