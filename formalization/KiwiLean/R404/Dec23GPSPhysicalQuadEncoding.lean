import KiwiLean.R404.Dec23GPSQuadTiling
import KiwiLean.R404.Dec23GPSMarkedPathLaw
import KiwiLean.R404.TriangularEuclideanDisk

/-! No continuum prior: construct the *literal* triangular-mesh compact
crossing state and its marked path law. The local finiteness proof uses
only the origin as another Voronoi competitor; no conformal or arm estimates
are needed. The three geometric formulae are the original physical formulae. -/
noncomputable section
open Real Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def scaled (R : ℝ) (s : Site) : Plane := R⁻¹ • equilateral s
def tile (R : ℝ) (s : Site) : Set Plane :=
  {u | ∀ y : Site, dist u (scaled R s) ≤ dist u (scaled R y)}

theorem exact_local_tiles {R : ℝ} (pos : 0 < R) : GPSQuad.LocalTiles (tile R) where
  closed s := by
    have H : tile R s = ⋂ y : Site, {u | dist u (scaled R s) ≤ dist u (scaled R y)} := by
      ext z; simp [tile]
    rw [H]
    exact isClosed_iInter (fun _ => isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const))
  finite K hk := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
    refine (finite_euclideanDisk ((2*B)*R+1)).subset ?_
    rintro s ⟨u,hu,near⟩
    have zero : scaled R 0 = 0 := by
      have e : equilateral 0 = 0 := norm_eq_zero.mp euclideanRadius_zero
      simp [scaled,e]
    have close := near (0:Site)
    change dist u (scaled R s) ≤ dist u (scaled R 0) at close
    rw [zero,dist_zero_right] at close
    have bound := dist_triangle (scaled R s) u 0
    rw [dist_zero_right,dist_zero_right,dist_comm (scaled R s) u] at bound
    have huB : ‖u‖ ≤ B := hB u hu
    have eq : ‖scaled R s‖ = euclideanRadius s / R := by
      rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),euclideanRadius,div_eq_inv_mul]
    rw [eq] at bound
    have W : euclideanRadius s / R ≤ 2*B := by linarith
    have H := (div_le_iff₀ pos).mp W
    change euclideanRadius s < (2*B)*R+1
    linarith

abbrev State := GPSQuad.CanonicalState Plane
instance : MeasurableSpace State := borel State
instance : BorelSpace State := ⟨rfl⟩

def encode (R : ℝ) (hR : 0 < R) : Config → State := GPSQuad.tileState (exact_local_tiles hR)
theorem continuous_encode (R : ℝ) (hR : 0 < R) : Continuous (encode R hR) :=
  GPSQuad.continuous_tileState (exact_local_tiles hR)

theorem encode_exact (R : ℝ) (hR : 0 < R) (w : Config) (q : GPSQuad.Quad Plane) :
    q ∈ (encode R hR w).crossed ↔ GPSQuad.crossed (⋃ z ∈ openSites w, tile R z) q := Iff.rfl

theorem physical_encoded_marked_path_slice (R : ℝ) (hR : 0 < R) {r : ℝ} (hr : 0 < r)
    (p : GPSMarks.Bias) (hp : (p:ℝ) ∈ Ioo (0:ℝ) 1) :
    MeasurePreserving (fun x : GPSMarks.Path State => x.val (GPSMarks.signedLogTime r p))
      (GPSMarks.markedPathLaw (continuous_encode R hR) (continuous_encode R hR).measurable r hr.le :
        Measure (GPSMarks.Path State)) ((siteLaw p).map (encode R hR)) :=
  GPSMarks.markedPathLaw_slice _ _ _ hr p hp

#print axioms exact_local_tiles
#print axioms encode_exact
#print axioms physical_encoded_marked_path_slice
end KiwiLean.R404.Triangular.GPSPlane
