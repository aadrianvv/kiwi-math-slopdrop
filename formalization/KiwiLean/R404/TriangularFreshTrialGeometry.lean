import KiwiLean.R404.TriangularFreshContact
import KiwiLean.R404.TriangularAttachmentReplacement
import KiwiLean.R404.TriangularTerminalGeometry

/-! R404: turn the full-strip large/small contour test in FISHER §2
into a success measurable using only fresh upper bits. The large
contour is hit by the crossing; the connecting walk hits both open
contours. First contact trims the resulting attachment to the upper
component. RSW/Harris is needed only for the full-strip test's mass. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

theorem boxAround_subset_add {a z : Site} {v r : ℕ} (h : latticeDist a z ≤ v) :
    boxAround z r ⊆ boxAround a (v+r) :=
  fun x hx => (latticeDist_triangle a z x).trans (Nat.add_le_add h hx)

theorem boxAround_subset_wideStrip {a : Site} {column : ℤ} {t : ℕ}
    (h : |a.1-column| ≤ 2*(t : ℤ)) :
    boxAround a (11*t) ⊆ wideStrip t column := by
  intro x hx
  rw [boxAround_eq_prod] at hx
  have ha := hx.1.1
  have hb := hx.1.2
  have hc : |x.1-a.1| ≤ 11*(t : ℤ) := abs_le.mpr ⟨by push_cast at ha; omega,by push_cast at hb; omega⟩
  have he : x.1-column = (x.1-a.1)+(a.1-column) := by ring
  change |x.1-column| ≤ 20*(t : ℤ)
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add hc h).trans (by omega))

theorem walk_between_finitePath_vertices {n : ℕ} (u : Fin (n+1) → Site)
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    {a b : Site} (ha : a ∈ Set.range u) (hb : b ∈ Set.range u) :
    Walk (Set.range u) a b := by
  have hw (i : Fin (n+1)) : Walk (Set.range u) (u 0) (u i) :=
    Fin.induction (Walk.refl ⟨0,rfl⟩) (fun j h => h.tail (hu j) ⟨j.succ,rfl⟩) i
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact (hw i).symm.trans (hw j)

/-- Independent bits only on the fresh upper side of one strip. -/
def freshOpenSites {n : ℕ} (u : Fin (n+1) → Site) (t : ℕ) (column : ℤ) (top : ℝ)
    (b : aboveCrossing u t column top → Bool) : Set Site :=
  {x | ∃ hx : x ∈ aboveCrossing u t column top, b ⟨x,hx⟩ = true}

def freshAttachmentEvent {n : ℕ} (u : Fin (n+1) → Site) (t : ℕ) (column : ℤ)
    (top : ℝ) (z : Site) : Set (aboveCrossing u t column top → Bool) :=
  {b | ∃ D : AnnularCandidate z t,
    D.boundary ⊆ freshOpenSites u t column top b ∧
    ∃ a ∈ D.boundary, ∃ x y,
      Walk (freshOpenSites u t column top b) a x ∧ adjacent x y ∧ y ∈ Set.range u}

theorem freshOpenSites_read {n : ℕ} (u : Fin (n+1) → Site) (t : ℕ) (column : ℤ) (top : ℝ)
    (ω : Config) :
    freshOpenSites u t column top (fun x => ω x.val) =
      openSites ω ∩ aboveCrossing u t column top := by
  ext x
  exact ⟨fun ⟨ha,hb⟩ => ⟨hb,ha⟩,fun ⟨ha,hb⟩ => ⟨hb,ha⟩⟩

/-- Site membership of the fresh open set is a coordinate event even
if the component extends upward without a height cutoff. -/
theorem measurableSet_mem_freshOpenSites {n : ℕ} (u : Fin (n+1) → Site) (t : ℕ)
    (column : ℤ) (top : ℝ) (x : Site) :
    MeasurableSet {b | x ∈ freshOpenSites u t column top b} := by
  by_cases hx : x ∈ aboveCrossing u t column top
  · have he : {b | x ∈ freshOpenSites u t column top b} =
        (fun b => b ⟨x,hx⟩) ⁻¹' ({true} : Set Bool) := by
      ext b
      change (∃ h : x ∈ aboveCrossing u t column top, b ⟨x,h⟩ = true) ↔ b ⟨x,hx⟩ = true
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hx,h⟩⟩
    rw [he]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · have he : {b | x ∈ freshOpenSites u t column top b} = ∅ := by ext b; simp [freshOpenSites,hx]
    rw [he]
    exact MeasurableSet.empty

theorem measurableSet_freshAttachmentEvent {n : ℕ} (u : Fin (n+1) → Site) (t : ℕ)
    (column : ℤ) (top : ℝ) (z : Site) : MeasurableSet (freshAttachmentEvent u t column top z) := by
  let V := aboveCrossing u t column top → Bool
  have hb (D : AnnularCandidate z t) :
      MeasurableSet {b : V | D.boundary ⊆ freshOpenSites u t column top b} := by
    have he : {b : V | D.boundary ⊆ freshOpenSites u t column top b} =
        ⋂ x : D.boundary, {b : V | x.val ∈ freshOpenSites u t column top b} := by
      ext b
      simp only [subset_def,mem_ofPred_eq,mem_iInter,Subtype.forall]
    rw [he]
    exact MeasurableSet.iInter fun x => measurableSet_mem_freshOpenSites u t column top x.val
  let W := {p : Site × Site // adjacent p.1 p.2 ∧ p.2 ∈ Set.range u}
  have hw (D : AnnularCandidate z t) :
      MeasurableSet {b : V | ∃ a ∈ D.boundary, ∃ x y,
        Walk (freshOpenSites u t column top b) a x ∧ adjacent x y ∧ y ∈ Set.range u} := by
    have he : {b : V | ∃ a ∈ D.boundary, ∃ x y,
        Walk (freshOpenSites u t column top b) a x ∧ adjacent x y ∧ y ∈ Set.range u} =
        ⋃ a : D.boundary, ⋃ p : W, {b : V | Walk (freshOpenSites u t column top b) a.val p.val.1} := by
      ext b
      simp only [mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨a,ha,x,y,hwalk,hxy,hy⟩ => ⟨⟨a,ha⟩,⟨(x,y),hxy,hy⟩,hwalk⟩,
        fun ⟨a,p,hwalk⟩ => ⟨a.val,a.property,p.val.1,p.val.2,hwalk,p.property.1,p.property.2⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun p =>
      measurableSet_walk (measurableSet_mem_freshOpenSites u t column top) a.val p.val.1
  have he : freshAttachmentEvent u t column top z =
      ⋃ D : AnnularCandidate z t,
        {b : V | D.boundary ⊆ freshOpenSites u t column top b} ∩
          {b : V | ∃ a ∈ D.boundary, ∃ x y,
            Walk (freshOpenSites u t column top b) a x ∧ adjacent x y ∧ y ∈ Set.range u} := by
    ext b
    simp only [freshAttachmentEvent,mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    rfl
  rw [he]
  exact MeasurableSet.iUnion fun D => (hb D).inter (hw D)

/-- The literal full-strip event used to lower-bound the fresh event:
small and large open surrounding contours, and an open path from
inside the small one to outside the large one. -/
def fullStripAttachmentTest (t : ℕ) (column : ℤ) (peak z : Site) : Set Config :=
  {ω | ∃ (D : AnnularCandidate z t) (C : LatticeCycle),
    D.IsOpen ω ∧ C.Surrounds peak ∧
    (∀ x ∈ C.vertices, 9*t ≤ latticeDist peak x ∧ latticeDist peak x ≤ 11*t) ∧
    C.vertices ⊆ openSites ω ∧
    ∃ x ∈ boxAround z (t/4), ∃ y ∉ boxAround peak (11*t),
      Walk (openSites ω ∩ wideStrip t column) x y}

/-- Deterministic FISHER full-strip-to-fresh implication. The large
circuit is hit by the given crossing because its peak lies inside
and it has an endpoint outside. The joining walk hits both circuits.
The path to the crossing can then be stopped at its first contact. -/
theorem fullStripAttachmentTest_subset_fresh {n : ℕ} (hn : 0 < n) (u : Fin (n+1) → Site)
    (hu : ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ))
    {t : ℕ} (ht : 20 ≤ t) (column : ℤ) (top : ℝ) (peak z : Site)
    (hp : peak ∈ Set.range u) (hcol : |peak.1-column| ≤ 2*(t : ℤ))
    (hclose : latticeDist peak z ≤ 5*t)
    (hout : ∃ a ∈ Set.range u, a ∉ boxAround peak (11*t))
    (hFresh : boxAround z t ⊆ aboveCrossing u t column top) :
    fullStripAttachmentTest t column peak z ⊆
      (fun ω : Config => fun x : aboveCrossing u t column top => ω x.val) ⁻¹'
        freshAttachmentEvent u t column top z := by
  rintro ω ⟨D,C,hD,hC,hAnn,hOpen,start,hstart,y,hy,hw⟩
  let U := openSites ω ∩ wideStrip t column
  have hbox := boxAround_subset_wideStrip hcol
  obtain ⟨hLargeInner,hLargeOuter⟩ :=
    C.annular_inside_sandwich (r := 6*t) (R := 11*t) hC
      (fun x hx => by have h := (hAnn x hx).1; omega) (fun x hx => (hAnn x hx).2)
  have hSmallBox : boxAround z t ⊆ boxAround peak (6*t) := by
    convert boxAround_subset_add (r := t) hclose using 2; omega
  have hSmallInside : D.inside ⊆ boxAround peak (11*t) :=
    fun x hx => (show latticeDist peak x ≤ 6*t from hSmallBox (D.inside_subset_box hx)).trans (by omega)
  have hsBox : start ∈ boxAround z t :=
    (show latticeDist z start ≤ t/4 from hstart).trans (by omega)
  have hzD : start ∈ D.inside := D.inner_box_inside ht hstart
  have hzC := hLargeInner (hSmallBox hsBox)
  have hExit {E : LatticeCycle} (center : Site) (hs : start ∈ E.inside center)
      (htgt : y ∉ E.inside center) : ∃ v ∈ E.vertices, Walk U start v := by
    rcases hw.stay_or_first_exit hs with hstay | ⟨a,b,ha,hab,hb,hb'⟩
    · exact (htgt hstay.target_mem.2).elim
    · exact ⟨b,E.adjacent_leave_inside ha.target_mem.2 hab hb', (ha.mono inter_subset_left).tail hab hb⟩
  obtain ⟨a,ha,hza⟩ := hExit z hzD (fun hh => hy (hSmallInside hh))
  obtain ⟨b,hb,hzb⟩ := hExit peak hzC (fun hh => hy (hLargeOuter hh))
  obtain ⟨out,hout',houtside⟩ := hout
  have hpath := walk_between_finitePath_vertices u hu hp hout'
  have hpeakC := C.center_mem_inside hC.1
  have hContact : ∃ c ∈ C.vertices, c ∈ Set.range u := by
    rcases hpath.stay_or_first_exit hpeakC with hstay | ⟨v,c,hv,he,hc,hc'⟩
    · exact (houtside (hLargeOuter hstay.target_mem.2)).elim
    · exact ⟨c,C.adjacent_leave_inside hv.target_mem.2 he hc',hc⟩
  obtain ⟨c,hc,hcr⟩ := hContact
  have hCopen : C.vertices ⊆ U := fun x hx => ⟨hOpen hx,hbox ((hAnn x hx).2)⟩
  have hbcu : Walk U b c := (C.walk_vertices hb hc).mono hCopen
  have hac := (hza.symm.trans hzb).trans hbcu
  have habove : a ∈ aboveCrossing u t column top := hFresh (D.boundary_subset_box ha)
  obtain ⟨x,y,hax,hxy,_,hy⟩ := first_contact_from_above hn hu
    (U := U) inter_subset_right habove hcr hac
  have hmono : U ∩ aboveCrossing u t column top ⊆ openSites ω ∩ aboveCrossing u t column top :=
    fun _ h => ⟨h.1.1,h.2⟩
  change (fun x : aboveCrossing u t column top => ω x.val) ∈ freshAttachmentEvent u t column top z
  unfold freshAttachmentEvent
  simp only [mem_ofPred_eq,freshOpenSites_read]
  exact ⟨D,fun v hv => ⟨hD hv,hFresh (D.boundary_subset_box hv)⟩,
    a,ha,x,y,hax.mono hmono,hxy,hy⟩

#print axioms measurableSet_freshAttachmentEvent
#print axioms fullStripAttachmentTest_subset_fresh

end KiwiLean.R404.Triangular
