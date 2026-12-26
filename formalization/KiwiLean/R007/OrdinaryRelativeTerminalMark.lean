import KiwiLean.R007.OrdinaryCutTerminalTight
import KiwiLean.R007.OrdinaryTerminalReferenceFloor
/-! Remove absolutely every white-noise and reference assumption.
The terminal two-wing contrast of an actual Gibbs partition is tight
conditionally on passing every original integer cut, uniformly over M. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory

theorem original_cut_terminal_relative {ε:ℝ}(eps:0<ε):
    ∃X:ℝ,0<X ∧ ∃ N:ℕ,∀ {m:ℕ},N≤m→∀{M:ℝ}(mp:0<M),(m:ℝ)≤M→
    (pairLaw (expTilt M mp) m).real ((event m)∩{v|X<lastWingContrast m M v})≤ε*signPrice mp m:=by
  obtain ⟨Ω,ms,P,pr,J,law⟩:=exists_family Gaussian.Driving
  obtain ⟨r,ar,r1,br,eh⟩:=terminal_grid_parameters
  obtain ⟨c,cp,N,fl⟩:=terminal_grid_floor J law ar r1 br
  obtain ⟨X,xp,tail⟩:=original_cut_contrast_tight J law ar r1 br eh (mul_pos eps cp)
  refine ⟨X,xp,N,?_⟩
  intro m hm M mp lim
  obtain ⟨p,time,base⟩:=fl hm mp lim
  have H:=tail p mp lim time
  rw [mul_assoc] at H
  exact H.trans (mul_le_mul_of_nonneg_left base eps.le)
#print axioms original_cut_terminal_relative
end KiwiLean.R007.Gaussian
