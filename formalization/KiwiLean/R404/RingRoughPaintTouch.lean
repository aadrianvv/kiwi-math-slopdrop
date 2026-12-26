import KiwiLean.R404.RingRoughPaintCuts

/-! If the larger marked squares see a constant raster, a fixed
lattice gap to an exposed shoulder would already give an incidence
removed by the physical query rule. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {k K r s : ℕ} {f : Fin k → Site}
  {D P Q : Set Site} {live left right : Fin k → Prop}

theorem shore_close {i : Fin k} {y : Site}
    (hy : y ∈ shore (patch f r D i)) : latticeDist (f i) y ≤ r+1 := by
  obtain ⟨z,hz,adj⟩ := hy
  exact (latticeDist_triangle _ z _).trans
    (Nat.add_le_add hz.2 (adjacent_latticeDist_le_one (adjacent_symm adj)))

theorem no_touch (fixed : FixedPaint f s D P Q live left right) (slack : r+1+K ≤ s)
    {j : Bank k} {i : Fin k} (valid : physicalQuery Sum.inr (contact live left right) j (.inr i))
    {x y : Site} (hx : x ∈ paintBank (patch f r D) P Q j)
    (hy : y ∈ shore (patch f r D i)) (xy : latticeDist x y ≤ K) : False := by
  have xi : latticeDist (f i) x ≤ s := calc
    _ ≤ latticeDist (f i) y + latticeDist y x := latticeDist_triangle ..
    _ ≤ r+1+K := Nat.add_le_add (shore_close hy) ((latticeDist_comm _ _).trans_le xy)
    _ ≤ s := slack
  obtain ⟨z,hz,_⟩ := hy
  have on := (fixed.state i z (show latticeDist _ _ ≤ s from
    (show latticeDist _ _ ≤ r from hz.2).trans (by omega))).1.mp hz.1
  rcases j with ⟨_ | _⟩ | b
  · exact valid.2 i rfl ⟨on,(fixed.state i x xi).2.1.mp hx⟩
  · exact valid.2 i rfl ⟨on,(fixed.state i x xi).2.2.mp hx⟩
  have far := fixed.apart (show b ≠ i by intro e; exact valid.1 (by rw [e]))
  have close := (latticeDist_triangle (f b) x (f i)).trans
    (Nat.add_le_add (shore_close hx) ((latticeDist_comm _ _).trans_le xi))
  omega

variable {γ δ : ℝ} {B : Finset Site} {y : Tuple k} {T : PixelTest}

theorem raster_touch (dp : 0 < δ) (clear : rasterClear γ (2*δ) B y T)
    {j : Bank k} {i : Fin k} (valid : physicalQuery Sum.inr (rasterInc γ B y T) j (.inr i))
    (near : ∀ᶠ n in atTop, Meets (raster γ δ B y T (j,.inr i)) K n) : False := by
  have gap := ((thickness_rate dp).add (1+K)).order (thickness_rate (show 0 < 2*δ by positivity))
    (by linarith)
  obtain ⟨n,ok,slack,x,⟨_,hx⟩,z,⟨_,hz⟩,le⟩ := (clear.and (gap.and near)).exists
  simp only [raster,outsideProbe,target_paint,masked_exact,sites_pixels] at hx hz
  have wide : thickness δ n+1+K ≤ thickness (2*δ) n := by omega
  exact no_touch ok wide valid hx hz le

#print axioms raster_touch
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
