import KiwiLean.R404.RingRoughBankAngular
import KiwiLean.R404.Dec25CorridorCoarseCell

/-! Cropped paint shoulders are literal unions of shifted rectangles.
All painted sites are removed from the path domain even where one
paint overlaps the coarse mask. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k : ℕ} (f : ℕ → Fin k → Site) (r : ℕ → ℕ) (D P Q : Banks)

def holes : Banks := Finset.univ.biUnion fun i => box (fun n => f n i) r

theorem outside (n : ℕ) (x : Site) :
    x ∉ sites (holes f r) n ↔ x ∈ paintExterior (Finset.univ.image (f n)) (r n) := by
  simp [holes,mem_join,sites_box,paintExterior]

def target : Bank k → Banks
  | .inl false => P
  | .inl true => Q
  | .inr i => near (clip D (box (fun n => f n i) r))

theorem target_exact (j : Bank k) (n : ℕ) :
    sites (target f r D P Q j) n =
      bank (patch (f n) (r n) (sites D n)) (sites P n) (sites Q n) j := by
  rcases j with ⟨_ | _⟩ | i
  · rfl
  · rfl
  simp only [target,bank,sites_near,sites_clip,sites_box,patch]

theorem target_paint (j : Bank k) (n : ℕ) :
    sites (target f r D P Q j) n =
      paintBank (patch (f n) (r n) (sites D n)) (sites P n) (sites Q n) j := by
  rw [target_exact]
  rcases j with ⟨_ | _⟩ | i <;> rfl

def outsideProbe (b : Bool) (pair : Bank k × Bank k) : Probe :=
  ⟨fun _ => 0,remove D (holes f r),b,target f r D P Q pair.1,target f r D P Q pair.2⟩

theorem outside_exact (b : Bool) (pair : Bank k × Bank k) (n : ℕ) :
    (outsideProbe f r D P Q b pair).read n =
      {ω | across (exterior (f n) (r n) (sites D n) b ω)
        (sites (target f r D P Q pair.1) n) (sites (target f r D P Q pair.2) n)} := by
  simp only [outsideProbe,Probe.read,Probe.test,zero_shift,Set.preimage_id,sites_remove,
    Set.mem_sdiff,outside,and_assoc,exterior,paintExteriorColor]

def cells (B : Finset Site) : Banks := B.image fun j n => coarseRect (r n) j

theorem sites_cells (B : Finset Site) (n : ℕ) :
    sites (cells r B) n = {x | cell (r n) x ∈ B} := by
  unfold cell
  rw [removed_cells]
  ext x
  simp only [sites,cells,mem_ofPred_eq,Finset.mem_image,mem_iUnion,exists_prop]
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,hx⟩
    exact ⟨j,hj,hx⟩
  exact fun ⟨j,hj,hx⟩ => ⟨_,⟨j,hj,rfl⟩,hx⟩

def thickness (δ : ℝ) (n : ℕ) := ⌊δ*meshRadius n⌋₊

def masked (γ : ℝ) (B : Finset Site) (T : PixelTest) : Banks :=
  remove (pixels T.domain) (cells (thickness γ) B)

theorem masked_exact (γ : ℝ) (B : Finset Site) (T : PixelTest) (n : ℕ) :
    sites (masked γ B T) n = rasterDomain γ B T n := by
  rw [masked,sites_remove,sites_pixels,sites_cells];rfl

#print axioms outside_exact
#print axioms masked_exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
