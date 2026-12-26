import KiwiLean.R404.RingRoughBankPortal

/-! Joint increasing prices of unpainted two-rectangle queries suffice
for the actual positive disk amplitude. The atlas and annular probes
are both taken on the integer schedule. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def colors {l : ℕ} (T : Palette l) (i : Fin 3) : Banks :=
  (T i).toFinset.image fun p n => pixelRect (meshRadius n) p.val

theorem sites_colors {l : ℕ} (T : Palette l) (i : Fin 3) (n : ℕ) :
    sites (colors T i) n = atlasPanel T (meshRadius n) i := by
  ext x
  simp only [colors,sites,mem_ofPred_eq,Finset.mem_image,Set.mem_toFinset,atlasPanel]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,hx⟩
    exact ⟨p,hp,(pixelRect_exact (mesh_pos n) p.val x).mpr hx⟩
  rintro ⟨p,hp,hx⟩
  exact ⟨_,⟨p,hp,rfl⟩,(pixelRect_exact (mesh_pos n) p.val x).mp hx⟩

def atlasProbe {l : ℕ} (i : ℕ) (T : Palette l) (j : Option Bool) : Probe :=
  let c := box (fun _ => 0) (fun n => ⌊panelStep i*meshRadius n⌋₊)
  ⟨fun _ => 0,remove (colors T 0) c,true,
    match j with | some true => colors T 2 | _ => colors T 1,
    match j with | none => colors T 2 | some _ => near c⟩

theorem zero_shift : shiftConfig (0 : Site) = id := by
  funext ω x; simp [shiftConfig]

theorem atlas_exact {l : ℕ} (i : ℕ) (T : Palette l) (j : Option Bool) :
    (atlasProbe i T j).read = fun n => atlasSignal i T j (meshRadius n) := by
  funext n
  have eq (ω : Config) (D C : Set Site) :
      {x | x ∈ D \ C ∧ ω x = true} = (openSites ω ∩ D) \ C := by
    ext; simp only [openSites,mem_inter_iff,mem_ofPred_eq,Set.mem_sdiff];tauto
  rcases j with _ | (_ | _) <;>
    simp only [atlasProbe,Probe.read,Probe.test,sites_remove,sites_near,sites_colors,
      sites_box,zero_shift,Set.preimage_id,eq,atlasSignal]

def panels : Set Probe :=
  ⋃ l : ℕ, ⋃ i : ℕ, ⋃ _ : atlasClean l i, ⋃ T : Palette l, range (atlasProbe i T)

theorem read_panels : atlasSignals meshRadius ⊆ Probe.read '' panels := by
  simp only [Set.subset_def,atlasSignals,panels,mem_iUnion,mem_range,mem_image]
  rintro _ ⟨l,i,clear,T,j,rfl⟩
  exact ⟨_,⟨l,i,clear,T,j,rfl⟩,atlas_exact ..⟩

def tests (S : Set Probe) : Set Signal := ⋃ H ∈ S, H.votes

theorem increasing {S : Set Probe} {E : Signal} (h : E ∈ tests S) (n : ℕ) :
    Monotone (fun ω => ω ∈ E n) := by
  obtain ⟨H,_,p,_,q,_,rfl⟩ := mem_iUnion₂.mp h
  exact H.increasing p q n

theorem from_tests {S : Set Probe} {T : Set Signal} (prices : PositivePrices (tests S))
    (sub : ∀ E ∈ T, (∃ H ∈ S, H.read = E) ∨ E = fun _ => ∅) : PositivePrices T := by
  apply transfer prices
  intro E h
  rcases sub E h with ⟨H,hh,rfl⟩ | rfl
  · exact H.adjoin (fun _ hx => mem_iUnion₂.mpr ⟨H,hh,hx⟩)
  simpa only [compl_univ] using (full (S:=tests S)).neg

end Banks
open Banks

def AngularRectanglePrices : Prop :=
  ∃ L, PositivePrices (tests (portals (fun _ => 0) L ∪ panels))

theorem AngularRectanglePrices.paths (prices : AngularRectanglePrices) : IntegerPathPrices := by
  obtain ⟨L,h⟩ := prices
  refine ⟨L,from_tests h ?_⟩
  rintro E (he|he)
  · obtain ⟨H,hH,eq⟩ := read_portals _ _ he
    exact .inl ⟨H,.inl hH,eq⟩
  obtain ⟨H,hH,eq⟩ := read_panels he
  exact .inl ⟨H,.inr hH,eq⟩

theorem sharp_of_rectangle_prices (charts : DomainCharts) (read : AngularRectanglePrices) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_integer_paths charts read.paths

#print axioms Banks.increasing
#print axioms sharp_of_rectangle_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
