import KiwiLean.R404.RingCountableCalibration
import KiwiLean.R404.RingScalarCoupledL2
import KiwiLean.R404.RingOriginalLocal95
import KiwiLean.R404.RingDGLZGPSNegativeBias
import KiwiLean.R404.RingCanonicalDiskRim
/-! Only the scalar GPS Cor. 4.16 for a countable shrinking sequence of four-sided
windows inside ONE annulus, DGLZ's one-disk arm asymptotic, and the original bounded
weak fixed-time theorem at λ=-1 & Eq.(9.2). No assumed square amplitude, no weak
law for a full pivotal measure, second-moment bound, or whole-plane trajectory. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set Filter MeasureTheory GPSBump Clock
open scoped ENNReal Topology
def probeWidth (j:ℕ):ℝ:=((j:ℝ)+9)⁻¹
theorem probeWidth_pos (j:ℕ):0<probeWidth j:=by unfold probeWidth;positivity
theorem probeWidth_small (j:ℕ):probeWidth j<1/8:=by
 unfold probeWidth
 rw [inv_eq_one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
 have n:=Nat.cast_nonneg (α:=ℝ) j
 linarith
theorem probeWidth_lim:Tendsto probeWidth atTop (𝓝 0):=
 tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (9:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
def Scalar416:Prop:=∀j:ℕ,CoupledL2 atTop (rawOpenLaw (probeWidth j))
theorem square_from_scalar416 {T:ℝ→Set Site}{C d:ℝ}(disk:DiskInput T C d)(gps:Scalar416):
    ∃c:ℝ,0<c ∧ Sharp fourArm c:=by
 apply square_from_open_windows disk probeWidth probeWidth_pos probeWidth_lim
 intro j
 obtain ⟨a,ma⟩:=(gps j).means
 exact ⟨a,ma.congr' ((eventually_ge_atTop (2:ℝ)).mono (fun _ big=>mean_of_literal_open (probeWidth_pos j) (probeWidth_small j) big))⟩
#print axioms square_from_scalar416
end KiwiLean.R404.Triangular.PivotalTest
namespace KiwiLean.R404.Triangular.DiskThreshold
open Filter MeasureTheory GPSPlane PivotalTest
open scoped Topology
theorem one_native_anchor_from_416_and_95 {d:ℝ}(dp:0<d)
    (disk:Clock.Sharp (fun r=>Clock.annularWeight (Clock.roundedDisk r)) d)
    (gps:Scalar416)(slice:GPSRoom.Local95 fixedSquareBias):
    ∃(v:ProbabilityMeasure GPSPlane.State)(a:ℝ),0<a ∧ Tendsto (natBiasLaw fixedSquareBias) atTop (𝓝 v) ∧
    Tendsto (fun n:ℕ=>((fixedSquareBias n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)):=by
 obtain ⟨v,hv⟩:=GPSRoom.native_law_from_local_slices _ slice.slices
 obtain ⟨c,cp,amp⟩:=square_from_scalar416 ((Clock.disk_domains_of_boundary_circles Clock.roundedDisk_eventual_circle).input dp disk) gps
 exact ⟨v,1/(2*c),one_div_pos.mpr (mul_pos (by norm_num) cp),hv,actual_gps_negative_raw cp amp⟩
#print axioms one_native_anchor_from_416_and_95
end KiwiLean.R404.Triangular.DiskThreshold
