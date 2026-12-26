import KiwiLean.R404.RingRoughWallAtlas

/-! The angular price criterion has a common domain description. Start
with any nonresonant finite table of axial pixels, and delete one
centered square. Its radius is an integer number of rounded rational
mesh widths, possibly reduced by a single lattice step. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def Punched (H : Probe) : Prop :=
  H.z = (fun _ => 0) ∧ ∃ (F : Finset Pixel) (d : ℚ) (k t : ℕ),
    GenericRaster F ∧ 0 < (d:ℝ) ∧ 1 ≤ k ∧ t ≤ 1 ∧
    ∀ n, sites H.D n = pixelSites F (meshRadius n) \
      boxAround 0 (k*⌊(d:ℝ)*meshRadius n⌋₊ - t)

theorem portal_punched {M : PortalCutoff} {H : Probe}
    (mem : H ∈ portals (fun _ => 0) M) : Punched H := by
  simp only [portals,mem_iUnion,mem_range] at mem
  obtain ⟨v,u,a,vu,ap,_,C,_,m,_,⟨b,i,j⟩,rfl⟩ := mem
  have lp : 0 < C*m := by have := i.isLt; omega
  let d : ℚ := a/(C*m:ℕ)
  have val : (d:ℝ) = (a:ℝ)/(C*m:ℕ) := by simp [d]
  have dp : 0 < (d:ℝ) := by rw [val]; positivity
  refine ⟨rfl,Rim.portalGrid v u vu,d,C*m,1,(Rim.flat_disk vu).choose_spec.1,dp,lp,le_rfl,?_⟩
  intro n
  simp only [portal,sites_remove,sites_pixels,sites_box,val,Rim.roadWidth,div_mul_eq_mul_div]

def entries {k : ℕ} (T : Palette k) := (T 0).toFinset.image Subtype.val

theorem entries_ok {k : ℕ} (T : Palette k) : GenericRaster (entries T) := by
  have sub : entries T ⊆ atlas k := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact p.property
  have gen := (atlas_exists k).choose_spec.1
  exact ⟨fun p hp => gen.1 p (sub hp),fun b p hp q hq => gen.2 b p (sub hp) q (sub hq)⟩

theorem panel_punched {H : Probe} (mem : H ∈ panels) : Punched H := by
  simp only [panels,mem_iUnion,mem_range] at mem
  obtain ⟨k,i,_,T,j,rfl⟩ := mem
  let d : ℚ := ((i:ℚ)+1)⁻¹
  have val : (d:ℝ) = panelStep i := by simp [d,panelStep]
  have dp : 0 < (d:ℝ) := by rw [val]; exact panel_step_pos i
  have eq : colors T 0 = pixels (entries T) := by
    rw [entries,pixels,Finset.image_image];rfl
  refine ⟨rfl,entries T,d,1,0,entries_ok T,dp,le_rfl,zero_le_one,?_⟩
  intro n
  simp only [atlasProbe,sites_remove,eq,sites_pixels,sites_box,val,one_mul,Nat.sub_zero]

#print axioms portal_punched
#print axioms panel_punched
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
