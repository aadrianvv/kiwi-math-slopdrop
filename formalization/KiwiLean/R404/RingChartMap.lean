import KiwiLean.R404.RingBiLipschitzCore
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-! # Source-faithful normalized charts as bounded functions in fixed rooms -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped NNReal BoundedContinuousFunction

def roomMap {V : Set Site} (D : DiskMap V) {r : ℝ} (hr : r<1) :
    closedBall (0:ℂ) r →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨_,((D.regular.1.div_const (radius V:ℂ)).continuousOn.mono (closedBall_subset_ball hr)).domRestrict⟩

theorem normalized_deriv_zero {V : Set Site} (D : DiskMap V) :
    deriv (normalizedMap D) 0 = 1 := by
  change deriv (fun z => D.map z / (radius V:ℂ)) 0 = 1
  rw [deriv_div_const,D.deriv_map,div_self (Complex.ofReal_ne_zero.mpr D.pos.ne')]


#print axioms normalized_deriv_zero

end KiwiLean.R404.RingTransfer
