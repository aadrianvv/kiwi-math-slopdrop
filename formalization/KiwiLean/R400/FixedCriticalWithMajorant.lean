module

public import KiwiLean.R400.FixedCriticalExclusion
public import KiwiLean.R400.FixedLogDerivativeEstimates

@[expose] public section

/-!
# Fixed-count Goldberg, assembled critical branch

A genuine radius-23 harmonic majorant with (7) suffices for the
critical-case contradiction: the residue gives the 0.69 trigger,
the checked Poisson estimates give (6), and the checked phase
comparison excludes the stationary critical point.
-/

namespace KiwiLean.R400.FixedCriticalWithMajorant

open Set Metric
open FixedCriticalLocalization FixedCriticalWeightBridge FixedCriticalExclusion FixedLogDerivativeEstimates

/-- No actual stationary critical point is compatible with the
critical-case majorant (7) and the manuscript's actual residues.
No derivative bound on L or lower bound Re L≥0.69 is assumed. -/
theorem no_critical_of_stationarity_and_majorant7 (m : UnitMarks) {aw bw cw : ℝ}
    (ap : 0 < aw) (bp : 0 < bw) (cp : 0 < cw)
    (abNe : m.a ≠ m.b) (acNe : m.a ≠ m.c) (bcNe : m.b ≠ m.c)
    (mass : aw+bw+cw = 1) (balance : (aw:ℂ)*m.a+(bw:ℂ)*m.b+(cw:ℂ)*m.c = 0)
    {R : ℝ} (radius : 39 ≤ R) {x : ℂ} (inside : ‖x‖ < R) (poleFree : m.cubic x ≠ 0)
    (stationary : weightedQ m aw bw cw R x = 0) {W L : ℂ → ℂ}
    (majorant : MajorantAt23 W L (868/100))
    (resB : Complex.exp (L m.b)*(m.b-x) = (m.b-m.a)*(m.b-m.c))
    (resC : Complex.exp (L m.c)*(m.c-x) = (m.c-m.a)*(m.c-m.b)) :
    False := by
  have holo (z : ℂ) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ L z := by
    have h : z ∈ ball (0:ℂ) 23 := by rw [mem_ball, dist_zero_right]; linarith
    exact (majorant.holomorphicL z h).differentiableAt (isOpen_ball.mem_nhds h)
  have estimate (trigger : 69/100 ≤ (L m.b).re) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ‖deriv L z‖ ≤ 97/100 :=
    (critical_bound6 majorant m.normB.le trigger hz).le
  exact no_critical_of_stationarity_and_bound6 m ap bp cp abNe acNe bcNe mass balance
    radius inside poleFree stationary holo resB resC estimate

end KiwiLean.R400.FixedCriticalWithMajorant
