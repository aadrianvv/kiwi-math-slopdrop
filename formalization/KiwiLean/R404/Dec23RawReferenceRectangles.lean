import KiwiLean.R404.Dec23FourBoxWindowExtension
import KiwiLean.R404.Dec23MeasuredReferenceUnits
/-! Characteristic rectangles from the raw physical four-arm window and
two true exponential crossing laws, without a spatial scaling limit. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm
theorem reference_rectangles_from_limit_and_crossings {c K:ℝ} (hc:0<c) (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (envelope:∃M D:ℝ,Pivotal.CriticalEnvelope M D)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K) (tails:OffCriticalCrossingDecay):ReferenceRectangleInputs:=by
  obtain ⟨a,q,k,U,G⟩:=joint_geometry_from_disk_limit_and_four hc lim envelope (show (0:ℝ)≤1 by norm_num) K1 (show (0:ℝ)<1 by norm_num) raw
  exact G.reference_inputs_of_measured_unit tails

theorem reference_rectangles_of_four_and_crossings {c η K:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (K1:1≤K) (raw:UniformFourBoxWindow 1 K) (tails:OffCriticalCrossingDecay):ReferenceRectangleInputs:=
  reference_rectangles_from_limit_and_crossings hc (disk.limit hη) (criticalEnvelope_of_disk hc hη disk) K1 raw tails

#print axioms JointFisherGeometry.all_reference_arms
#print axioms reference_rectangles_of_four_and_crossings
end KiwiLean.R404.Triangular
end
