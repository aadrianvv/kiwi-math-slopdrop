import KiwiLean.R404.Dec24GPSFromRank16Square
import KiwiLean.R398.PolygonTransfer

/-! The exact four-direction coefficient supplied by the already ranked
uniform prefactor theorem; at every positive mesh the actual original
GPS one-arm normalizer is nonzero, not merely eventually nonzero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.AreaAmplitude
open Set Filter Real Metric MeasureTheory KiwiLean.R398
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology

theorem gpsAreaBox_antitone_pos {s r : ℝ} (rs : r ≤ s) (rp : 0 < r) :
    gpsAreaBox s ≤ gpsAreaBox r := by
  rw [gpsAreaBox_eq_exterior (rp.trans_le rs),gpsAreaBox_eq_exterior rp]
  apply measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨z,hz,w,wz,far⟩
  exact ⟨z,hz,w,wz,rs.trans far⟩

theorem square_amplitude_from_uniform {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hu : Arm.UniformPrefactor c η) :
    0 < polygonCoefficient c 2 (fun _ => 1) ∧
    (∀ r : ℝ, 0 < r → 0 < gpsAreaBox r) ∧
    Tendsto (fun r : ℝ => r^oneArmExponent * gpsAreaBox r) atTop
      (𝓝 (polygonCoefficient c 2 (fun _ => 1))) := by
  obtain ⟨a,coeff,_⟩ := polygonAsymptotic_of_uniformPrefactor hc hη hu
  obtain ⟨positive,lim⟩ := SquareFromRank16.original_gps_area_amplitude a
  rw [coeff] at positive lim
  refine ⟨positive,?_,lim⟩
  intro r rp
  obtain ⟨s,hs⟩ := eventually_atTop.mp (lim.eventually (eventually_gt_nhds positive))
  let t := max r s
  have ht := hs t (le_max_right r s)
  have tp : 0 < t := rp.trans_le (le_max_left r s)
  have pos : 0 < gpsAreaBox t := pos_of_mul_pos_right ht (Real.rpow_nonneg tp.le _)
  exact pos.trans_le (gpsAreaBox_antitone_pos (le_max_left r s) rp)

#print axioms square_amplitude_from_uniform
end KiwiLean.R404.Triangular.AreaAmplitude
end
