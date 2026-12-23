import KiwiLean.R404.Dec23GPSCircleLocal
import KiwiLean.R404.Dec23SparsePairMeasurable
import KiwiLean.R404.Dec23EqualDiskCells
import KiwiLean.R404.Dec23AreaPointChart
/-! Exact fixed-circle occupation gates from GPS, before taking a limit.
The half-open measurement tile can be much smaller than the circle and
all of its sites use the same frozen center. Equilateral and complex
coordinates agree exactly at the physical mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical Topology

def oldCircleGate {ι:Type*}(cs:ι→PhysicalPlane)(idx:Site→ι)(R b:ℝ)(v:ArmLabels)(z:Site):Prop:=
  occupiedCircleGate (R • asComplex (cs (idx z))) (R*b) (shortcutThresholdConfig critical v) z

theorem frozen_circle_read {ι:Type*}(cs:ι→PhysicalPlane)(idx:Site→ι){R γ e:ℝ}(rp:0<R)
    (wide:8≤R*(2*γ/3))(room:e≤(2*γ/3)/16)(W:Finset Site)
    (own:∀z∈W,z∈locatedDisk R (cs (idx z)) e):
    (∀z:Site,MeasurableSet {v|oldCircleGate cs idx R (2*γ/3) v z}) ∧
    ∀v:ArmLabels,∀z∈W,(v∈siteArmFlag critical (γ*R) z→oldCircleGate cs idx R (2*γ/3) v z) ∧
      (oldCircleGate cs idx R (2*γ/3) v z→v∈siteArmFlag critical ((γ*R)/2) z):=by
  constructor
  · intro z
    exact (measurable_occupied_circle _ _ _).preimage (measurePreserving_shortcutThresholdConfig critical).measurable
  intro v z zw
  have cv:R • asComplex (scaledEquilateral R z)=center z:=by
    change R • (R⁻¹ • center z)=center z
    rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  have near:dist (center z) (R • asComplex (cs (idx z)))≤(R*(2*γ/3))/16:=by
    rw [←cv,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,asComplex_dist]
    calc R*dist (scaledEquilateral R z) (cs (idx z))≤R*((2*γ/3)/16):=
           mul_le_mul_of_nonneg_left ((show dist _ _≤e from own z zw).trans room) rp.le
         _=_:=by ring
  have test:=gps_circle_gate_between_exact_flags (R • asComplex (cs (idx z))) wide near critical v
  rwa [show 3*(R*(2*γ/3))/2=γ*R by ring] at test

/-- The axial root window has exactly the same fixed boundary at each
positive mesh: the floor and the division by twenty cancel for integer
site radii. There is no mesh-dependent limit of a boundary charge. -/
theorem site_in_fixed_axial_core (z:Site){R β:ℝ}(rp:0<R)(bp:0≤β):
    z∈reservoirCore 0 ⌊β*R⌋₊ ↔ ‖areaPoint R z‖≤β/20:=by
  have zero:areaPoint R 0=0:=by rw [areaPoint_coordinates];simp
  have dis:=areaPoint_dist rp 0 z
  rw [zero,dist_zero_left] at dis
  rw [mem_reservoirCore,dis]
  have num:0≤β*R:=mul_nonneg bp rp.le
  rw [Nat.le_div_iff_mul_le (by norm_num),Nat.le_floor_iff num,div_le_iff₀ rp]
  push_cast
  constructor <;> intro H <;> linarith only [H]

#print axioms frozen_circle_read
#print axioms site_in_fixed_axial_core
end KiwiLean.R404.Triangular.RecordCross
end
