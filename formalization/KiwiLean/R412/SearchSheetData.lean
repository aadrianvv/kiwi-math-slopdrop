import KiwiLean.R412.SearchGraphTransport

/-! The geometric window estimate for a calibrated scheme is the
estimate for the compiled labelled forest itself, including the point
multiplicity and the nonconstant occupied subsets. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.Adaptive.Sheet
open Threshold
variable {X I J B C L M E Y : Type*} [MetricSpace Y] [Fintype E] [Fintype X] {N : ℕ}
  {S : Sheet X I B L E N} {U : Sheet X J C M E N}
  {a : I ≃ J} (labels : Interpolation.LabelMatch S.labels U.labels a)
  (z : ∀ i,S.z i=U.z (a i)) (hg : S.graph=U.graph)
  (sc : S.scale=U.scale) (K : S.K=U.K)
variable {F : Interpolation U.graph Y} {b : ℝ} (H : U.Data F b)
include labels z hg sc K H

theorem data_on_input : S.Data (F.readOn hg) b where
  count := H.count
  hb := H.hb
  hk := by rw [K]; exact H.hk
  window := by rw [K]; exact labels.window F hg H.window
  scales := by rw [sc]; exact H.scales
  decreasing := by rw [sc]; exact H.decreasing
  anchor i hi := by rw [labels.points,z]; exact H.anchor _ ((labels.active i).mp hi)
  connected i hi := by rw [labels.points,hg]; exact H.connected _ ((labels.active i).mp hi)
  large := by rw [sc]; exact H.large

#print axioms data_on_input
end KiwiLean.R412.Adaptive.Sheet
