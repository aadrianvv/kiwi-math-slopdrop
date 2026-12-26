import KiwiLean.R404.RingRoughBankSnapshot
import KiwiLean.R404.Dec25CorridorRegularRaster

/-! The simultaneous raster can be selected with all walls off any
prescribed countable set of old axial levels, and no tie between
oppositely rounded faces, across the domain and both terminals. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def allPixels {S : Finset Index} (T : S → PixelTest) : Finset Pixel :=
  Finset.univ.biUnion fun i => (T i).domain ∪ (T i).left ∪ (T i).right

def avoids (F : Finset Pixel) (Z : Set ℝ) : Prop := pixelFacesGeneric F 1 Z

theorem clean_bracket (Z : Set ℝ) (ct : Z.Countable) (S : Finset Index) {t u : ℝ}
    (tp : 0 < t) (tu : t < u) (u1 : u < 1) :
    ∃ T : S → PixelTest, Bracket S t u T ∧ avoids (allPixels T) Z := by
  obtain ⟨D,L,H,p,_,good,ok⟩ := regular_raster_panel (fun i : S => pad t i) (fun i => pad u i)
    (fun i => easier i tp tu u1) Z ct meshRadius mesh_pos mesh_big
  let T : S → PixelTest := fun i =>
    ⟨(D i).image (grow p),(L i).image (grow p),(H i).image (grow p)⟩
  refine ⟨T,?_,?_⟩
  · filter_upwards [ok] with n test w
    exact ⟨fun h => (test w).1 (fun i => h i i.property),
      fun h i hi => (test w).2 h ⟨i,hi⟩⟩
  let F := Finset.univ.biUnion fun i => D i ∪ L i ∪ H i
  have sub : allPixels T ⊆ F.image (grow p) := by
    intro x hx
    obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hx
    change x ∈ (D i).image _ ∪ (L i).image _ ∪ (H i).image _ at mem
    rw [← Finset.image_union,← Finset.image_union] at mem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,hj⟩,rfl⟩
  intro b i hi j hj
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (sub hi)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (sub hj)
  simpa only [one_mul,grow] using good b v hv w hw

def cleanRaster (Z : Set ℝ) (ct : Z.Countable) : RasterSchedule :=
  fun S t u tp tu u1 => (clean_bracket Z ct S (by exact_mod_cast tp : (0:ℝ) < t)
    (by exact_mod_cast tu : (t:ℝ) < u) (by exact_mod_cast u1)).choose

theorem clean_valid (Z : Set ℝ) (ct : Z.Countable) : ValidRaster (cleanRaster Z ct) := by
  intro S t u tp tu u1
  exact (clean_bracket Z ct S (by exact_mod_cast tp : (0:ℝ) < t)
    (by exact_mod_cast tu : (t:ℝ) < u) (by exact_mod_cast u1)).choose_spec.1

theorem clean_avoids (Z : Set ℝ) (ct : Z.Countable) (S : Finset Index) (t u : ℚ)
    (tp : 0 < t) (tu : t < u) (u1 : u < 1) :
    avoids (allPixels (cleanRaster Z ct S t u tp tu u1)) Z :=
  (clean_bracket Z ct S (by exact_mod_cast tp : (0:ℝ) < t)
    (by exact_mod_cast tu : (t:ℝ) < u) (by exact_mod_cast u1)).choose_spec.2

#print axioms clean_valid
#print axioms clean_avoids
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
