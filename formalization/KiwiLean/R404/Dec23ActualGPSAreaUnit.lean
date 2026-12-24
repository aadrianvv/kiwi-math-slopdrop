import KiwiLean.R404.Dec23CriticalTwoPointUnits
import KiwiLean.R404.Dec23ClockSquareCore
import KiwiLean.R404.Dec23AntitoneMeshUnits
/-! Literal GPS §2.1 area denominator: a single origin site's occupied
hexagonal cluster touches the boundary of the Cartesian square of side
two in the rescaled lattice. Proposition 5.3 at distance d=2 is sufficient
at integer scales; actual connected-tile first hit extends it to all meshes. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped Topology ENNReal

def gpsSquareOneArm (R:ℝ):Set Config:={ω|∃x∈originCluster ω,x∈Clock.rim R}

theorem measurable_gpsSquareOneArm (R:ℝ):MeasurableSet (gpsSquareOneArm R):=by
  have eq:gpsSquareOneArm R=⋃ x:{x:Site // x∈Clock.rim R},{ω:Config|x.val∈originCluster ω}:=by
    ext ω
    simp [gpsSquareOneArm,and_comm]
  rw [eq]
  exact MeasurableSet.iUnion (fun x=>measurableSet_mem_originCluster x)

theorem gpsSquareOneArm_mono {r R:ℝ}(nonneg:0≤r)(le:r≤R):gpsSquareOneArm R⊆gpsSquareOneArm r:=by
  rintro ω ⟨x,own,z,tileX,touch⟩
  have near:Clock.square (center 0)≤r:=(Clock.square_le_norm _).trans ((center_norm _).trans_le (by simpa only [euclideanRadius_zero] using nonneg))
  obtain ⟨y,hit,P⟩:=Clock.hit_rim near (mem_originCluster_iff_walk.mp own) ⟨z,tileX,le.trans_eq touch.symm⟩
  exact ⟨y,mem_originCluster_iff_walk.mpr P,hit⟩

theorem actual_GPS_area_normalizer {c:ℝ}(cp:0<c)
    (disk:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c))
    (camia:CamiaPlaneConnectionLaw){Q:ℝ}(qp:0<Q)
    (gps:Tendsto (fun n:ℕ=>(siteLaw critical).real (pairAtDistanceTwo n)/((siteLaw critical).real (gpsSquareOneArm n))^2) atTop (𝓝 Q)):
    ∃C:ℝ,0<C ∧ Tendsto (fun R:ℝ=>R^armExponent*(siteLaw critical).real (gpsSquareOneArm R)) atTop (𝓝 C):=by
  obtain ⟨C,p,along⟩:=critical_area_unit_from_two_papers cp disk camia (fun n=>gpsSquareOneArm n) qp gps
  exact ⟨C,p,real_power_limit_from_antitone_nat (fun _ _ pos le=>measureReal_mono (gpsSquareOneArm_mono pos le)) along⟩

#print axioms measurable_gpsSquareOneArm
#print axioms gpsSquareOneArm_mono
#print axioms actual_GPS_area_normalizer
end KiwiLean.R404.Triangular.RecordCross
end
