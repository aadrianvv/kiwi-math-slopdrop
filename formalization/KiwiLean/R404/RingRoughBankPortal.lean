import KiwiLean.R404.RingRoughBankProbe

/-! The pixelated disk needs terminal tests only on the inside layer
of each exposed straight edge. The inner sector and exclusion gate
are read in the identical unpainted annulus. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def pixels (F : Finset Pixel) : Banks := F.image fun p n => pixelRect (meshRadius n) p

theorem sites_pixels (F : Finset Pixel) (n : ℕ) :
    sites (pixels F) n = pixelSites F (meshRadius n) := by
  ext x
  simp only [pixels,sites,mem_ofPred_eq,Finset.mem_image,pixelSites,mem_preimage,
    pixelUnion,mem_iUnion,exists_prop]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,hx⟩
    exact ⟨p,hp,(pixelRect_exact (mesh_pos n) p x).mpr hx⟩
  rintro ⟨p,hp,hx⟩
  exact ⟨_,⟨p,hp,rfl⟩,(pixelRect_exact (mesh_pos n) p x).mp hx⟩

def row {l : ℕ} (r : ℕ → ℕ) (j : Fin (8*l)) : Banks :=
  box (fun n => rowPoint l (r n) j) (fun n => 2*r n)

theorem sites_row {l : ℕ} (r : ℕ → ℕ) (j : Fin (8*l)) (n : ℕ) :
    sites (row r j) n = gate (r n) (rowPoint l (r n) j) :=
  sites_box ..

def portal (z : ℕ → Site) (F : Finset Pixel) (a : ℝ) (C m : ℕ)
    (q : Rim.RoadIndex (C*m)) : Probe :=
  let r := fun n => Rim.roadWidth a C m (meshRadius n)
  ⟨z,remove (pixels F) (box (fun _ => 0) (fun n => C*m*r n-1)),q.1,sectionAt r q.2.1,
    match q.2.2 with | none => edge (pixels F) | some j => row r j⟩

theorem portal_exact (z : ℕ → Site) (F : Finset Pixel) (a : ℝ) (C m : ℕ)
    (q : Rim.RoadIndex (C*m)) :
    (portal z F a C m q).read = fun n =>
      shiftConfig (z n) ⁻¹' Rim.portalSignal F a C m q (meshRadius n) := by
  funext n
  rcases q with ⟨b,i,_|j⟩
  · simp only [portal,Probe.read,Probe.test,sites_remove,sites_pixels,sites_box,sites_section,
      sites_edge,Rim.portalSignal,Rim.portTest,Rim.port,Set.mem_sdiff,and_assoc]
    ext ω
    constructor
    · exact fun ⟨x,hx,y,hy,w⟩ => ⟨x,hx,y,hy.2,w⟩
    exact fun ⟨x,hx,y,hy,w⟩ => ⟨x,hx,y,⟨w.target_mem.1,hy⟩,w⟩
  simp only [portal,Probe.read,Probe.test,sites_remove,sites_pixels,sites_box,sites_section,
    sites_row,Rim.portalSignal,Rim.portTest,Rim.port,Rim.secondGate,Set.mem_sdiff,and_assoc]

def portals (z : ℕ → Site) (L : PortalCutoff) : Set Probe :=
  ⋃ v : ℚ, ⋃ u : ℚ, ⋃ a : ℚ, ⋃ vu : (v:ℝ) < u, ⋃ _ : 0 < (a:ℝ), ⋃ _ : 4*(a:ℝ) < v,
    ⋃ C : ℕ, ⋃ _ : 4 ≤ C, ⋃ m : ℕ, ⋃ _ : L v u a C ≤ m,
      range (portal z (Rim.portalGrid v u vu) a C m)

theorem read_portals (z : ℕ → Site) (L : PortalCutoff) :
    portalSignals meshRadius z L ⊆ Probe.read '' portals z L := by
  simp only [Set.subset_def,portalSignals,portals,mem_iUnion,mem_range,mem_image]
  rintro _ ⟨v,u,a,vu,ap,w,C,cp,m,mp,q,rfl⟩
  exact ⟨_,⟨v,u,a,vu,ap,w,C,cp,m,mp,q,rfl⟩,portal_exact ..⟩

#print axioms read_portals
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
