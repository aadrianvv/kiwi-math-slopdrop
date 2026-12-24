import KiwiLean.R404.TriangularReservoirStripPacking
import KiwiLean.R404.TriangularFreshTrialProbability

/-! The three finite crossing tests used for the abstract upper strip
also work for the strictly interior part of a *fixed* rough circuit. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular
namespace LatticeCycle

variable (Γ : LatticeCycle)

def wiredStripCore (center : Site) (t : ℕ) (column : ℤ) : Set Site :=
  Γ.inside center ∩ wideStrip t column

def wiredStripAttachment (center : Site) (t : ℕ) (column : ℤ) (z : Site) :
    Set (Γ.wiredStripCore center t column → Bool) :=
  {b | ∃ D : AnnularCandidate z t,
    D.boundary ⊆ localOpenSites (Γ.wiredStripCore center t column) b ∧
    ∃ a ∈ D.boundary, ∃ x y,
      Walk (localOpenSites (Γ.wiredStripCore center t column) b) a x ∧
      adjacent x y ∧ y ∈ Γ.vertices}

theorem measurableSet_wiredStripAttachment (center : Site) (t : ℕ) (column : ℤ) (z : Site)
    (hFin : (Γ.inside center).Finite) :
    MeasurableSet (Γ.wiredStripAttachment center t column z) := by
  have : Finite (Γ.wiredStripCore center t column) := (hFin.subset inter_subset_left).to_subtype
  exact (to_countable _).measurableSet

theorem fullStripAttachmentTest_subset_wired {center : Site}
    {t : ℕ} (ht : 20 ≤ t) (column : ℤ) (peak z : Site)
    (hp : peak ∈ Γ.vertices) (hcol : |peak.1-column| ≤ 2*(t : ℤ))
    (hclose : latticeDist peak z ≤ 5*t)
    (hout : ∃ a ∈ Γ.vertices, a ∉ boxAround peak (11*t))
    (hFresh : boxAround z t ⊆ Γ.wiredStripCore center t column) :
    fullStripAttachmentTest t column peak z ⊆
      readColors (Γ.wiredStripCore center t column) ⁻¹' Γ.wiredStripAttachment center t column z := by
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
  have hExit {E : LatticeCycle} (c : Site) (hs : start ∈ E.inside c)
      (htgt : y ∉ E.inside c) : ∃ v ∈ E.vertices, Walk U start v := by
    rcases hw.stay_or_first_exit hs with hstay | ⟨a,b,ha,hab,hb,hb'⟩
    · exact (htgt hstay.target_mem.2).elim
    · exact ⟨b,E.adjacent_leave_inside ha.target_mem.2 hab hb', (ha.mono Set.inter_subset_left).tail hab hb⟩
  obtain ⟨a,ha,hza⟩ := hExit z hzD (fun hh => hy (hSmallInside hh))
  obtain ⟨b,hb,hzb⟩ := hExit peak hzC (fun hh => hy (hLargeOuter hh))
  obtain ⟨out,hv,houtside⟩ := hout
  have hpath := Γ.walk_vertices hp hv
  have hpeakC := C.center_mem_inside hC.1
  have hContact : ∃ c ∈ C.vertices, c ∈ Γ.vertices := by
    rcases hpath.stay_or_first_exit hpeakC with hstay | ⟨v,c,hv,he,hc,hc'⟩
    · exact (houtside (hLargeOuter hstay.target_mem.2)).elim
    · exact ⟨c,C.adjacent_leave_inside hv.target_mem.2 he hc',hc⟩
  obtain ⟨c,hc,hcr⟩ := hContact
  have hCopen : C.vertices ⊆ U := fun x hx => ⟨hOpen hx,hbox ((hAnn x hx).2)⟩
  have hbcu : Walk U b c := (C.walk_vertices hb hc).mono hCopen
  have hac := (hza.symm.trans hzb).trans hbcu
  have hf := hFresh (D.boundary_subset_box ha)
  have hc' : c ∉ Γ.inside center :=
    fun h => Set.disjoint_left.mp (Γ.inside_disjoint_vertices center) h hcr
  rcases hac.stay_or_first_exit hf.1 with hstay | ⟨x,y,hax,hxy,_,hy⟩
  · exact (hc' hstay.target_mem.2).elim
  · have H : U ∩ Γ.inside center ⊆ openSites ω ∩ Γ.wiredStripCore center t column :=
      fun z hz => ⟨hz.1.1,hz.2,hz.1.2⟩
    change readColors (Γ.wiredStripCore center t column) ω ∈ Γ.wiredStripAttachment center t column z
    unfold wiredStripAttachment
    simp only [mem_ofPred_eq,localOpenSites_read]
    exact ⟨D,fun v hv => ⟨hD hv,hFresh (D.boundary_subset_box hv)⟩,a,ha,x,y,hax.mono H,hxy,
      Γ.adjacent_leave_inside hax.target_mem.2 hxy hy⟩

#print axioms fullStripAttachmentTest_subset_wired
end LatticeCycle
end KiwiLean.R404.Triangular
