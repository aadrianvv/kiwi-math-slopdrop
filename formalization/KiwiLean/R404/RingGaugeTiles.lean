import KiwiLean.R404.RingAxialGauge
import KiwiLean.R398.TileBounds
import KiwiLean.R404.TriangularReservoirScale

/-! # Exact painted centers and a digitization collar

The fixed square made solid before a crossing test consists of axial
lattice sites, not of sites in an axis-aligned Euclidean square.
There is just one mesh-sized collar on either side of the union of
the corresponding *closed Voronoi hexagons*. -/

noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric KiwiLean.R404.Triangular KiwiLean.R398.Arm

theorem axial_center (s : Site) : axialValue (center s) = (siteRadius s:ℝ) := by
  have nz : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have r : (center s).re = (s.1:ℝ) + (s.2:ℝ)/2 := rfl
  have i : (center s).im = Real.sqrt 3*(s.2:ℝ)/2 := rfl
  have x : axialU (center s) = (s.1:ℝ) := by unfold axialU;rw [r,i];field_simp;ring
  have y : axialV (center s) = (s.2:ℝ) := by unfold axialV;rw [i];field_simp
  have cast (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
  unfold axialValue siteRadius
  rw [x,y,Nat.cast_max,cast,cast]

def captured (G : PlanarGauge) (r : ℝ) : Set Site := {s | G.value (center s) ≤ r}

theorem captured_paint (n : ℕ) : captured paintGauge n = boxAround 0 n := by
  ext s
  change axialValue (center s) ≤ (n:ℝ) ↔ latticeDist 0 s ≤ n
  rw [axial_center,latticeDist,sub_zero]
  exact_mod_cast Iff.rfl

theorem captured_disk (r : ℝ) : captured diskGauge r = disk r := by
  ext s
  change ‖center s‖ ≤ r ↔ euclideanRadius s ≤ r
  rw [center_norm]

theorem tile_collar (G : PlanarGauge) (r : ℝ) :
    {z : ℂ | G.value z < r-G.K} ⊆ tileRegion (captured G r) ∧
    tileRegion (captured G r) ⊆ {z : ℂ | G.value z ≤ r+G.K} := by
  constructor
  · apply interior_maximal _ (isOpen_lt G.continuous continuous_const)
    intro z hz
    obtain ⟨s,t⟩ := tile_near z
    refine mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨?_,t⟩⟩
    change G.value (center s) ≤ r
    have d := G.variation z (center s)
    have bd := mul_le_mul_of_nonneg_left (tile_bound t) G.pos.le
    change G.value z < r-G.K at hz
    linarith only [(abs_le.mp d).1,bd,hz]
  · intro z hz
    obtain ⟨s,h⟩ := mem_iUnion.mp (interior_subset hz)
    obtain ⟨cap,ht⟩ := mem_iUnion.mp h
    change G.value (center s) ≤ r at cap
    change G.value z ≤ r+G.K
    have d := G.variation z (center s)
    have bd := mul_le_mul_of_nonneg_left (tile_bound ht) G.pos.le
    linarith only [(abs_le.mp d).2,bd,cap]

#print axioms captured_paint
#print axioms captured_disk
#print axioms tile_collar
end KiwiLean.R404.RingTransfer
