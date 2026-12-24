import KiwiLean.R398.PeelDefect

/-!
# Monotone correspondence turns mean control into uniform control

Every arc of width h contains a point moved at most h if the
derivative defect is at most h³/64. A nondecreasing degree-one
boundary correspondence matching the map up to r then sandwiches
each point between two such anchors. This does not require the
lift to be continuous, nor a bound on the length of any deleted arc.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure Small (r h : ℝ) : Prop where
  pos : 0 < h
  tiny : h ≤ 1/100
  bound : r ≤ h^3/64

theorem Small.le {r h : ℝ} (s : Small r h) : r ≤ h := by
  have hs : h ≤ 1 := by linarith only [s.tiny]
  have lt : h ^ 3 ≤ h ^ 1 := pow_le_pow_of_le_one s.pos.le hs (by decide)
  rw [pow_one] at lt
  linarith only [s.pos,s.bound,lt]

namespace Move

variable {r h : ℝ} (M : Move r)

theorem good (sm : Small r h) (s : ℝ) :
    ∃ t ∈ Icc s (s+h), dist (M.F (direction t)) (direction t) ≤ h := by
  by_contra! bad
  have ge (t : ℝ) (ht : t ∈ Icc s (s+h)) : h^2/2 ≤ M.lack t := by
    have le := pow_le_pow_left₀ sm.pos.le (bad t ht).le 2
    linarith only [le,M.squared t]
  have le : s ≤ s + h := le_add_of_nonneg_right sm.pos.le
  have short : s + h ≤ s+2*π := by linarith only [sm.tiny,two_le_pi]
  have cmp := (intervalIntegral.integral_mono_on le intervalIntegrable_const
    (M.cont.intervalIntegrable s (s+h)) ge).trans
    ((intervalIntegral.integral_mono_interval le_rfl le short
      (Eventually.of_forall M.nonneg) (M.cont.intervalIntegrable s (s+2*π))).trans (M.mass s))
  rw [intervalIntegral.integral_const,smul_eq_mul] at cmp
  have hp := sm.pos
  have hi := mul_le_mul_of_nonneg_left sm.bound two_pi_pos.le
  have cap := mul_le_mul_of_nonneg_right pi_le_four (by positivity : 0 ≤ h^3)
  linarith only [cmp,hi,cap,show 0 < h^3 by positivity]

structure Match where
  A : ℝ → ℝ
  mono : Monotone A
  cycle : ∀ t, A (t+2*π) = A t + 2*π
  agrees : ∀ t, dist (M.F (direction t)) (direction (A t)) ≤ r

namespace Match

variable {M} (B : M.Match)

theorem anchor (sm : Small r h) (s : ℝ) :
    ∃ t ∈ Icc s (s+h), ∃ k : ℤ, |B.A t - k*(2*π) - t| ≤ 4*h := by
  obtain ⟨t,mem,good⟩ := M.good sm s
  obtain ⟨k,le⟩ := lift (B.A t) t
  refine ⟨t,mem,k,?_⟩
  have tri := dist_triangle (direction (B.A t)) (M.F (direction t)) (direction t)
  rw [dist_comm (direction (B.A t)) (M.F (direction t))] at tri
  linarith only [le,tri,good,B.agrees t,sm.le]

theorem local_lift (sm : Small r h) (t : ℝ) :
    ∃ k : ℤ, |B.A t - k*(2*π) - t| ≤ 10*h := by
  obtain ⟨a,⟨al,ar⟩,j,L⟩ := B.anchor sm (t-6*h)
  obtain ⟨b,⟨bl,br⟩,k,R⟩ := B.anchor sm (t+5*h)
  obtain ⟨ll,lr⟩ := abs_le.mp L
  obtain ⟨rl,rr⟩ := abs_le.mp R
  have l := B.mono (show a ≤ t by linarith only [ar,sm.pos])
  have u := B.mono (show t ≤ b by linarith only [bl,sm.pos])
  have cyc := B.mono (show b ≤ a+2*π by linarith only [br,al,two_le_pi,sm.tiny])
  rw [B.cycle] at cyc
  have eq := lift_match (j := j) (k := k) (l.trans u) cyc
    (by linarith only [lr,ar,bl,rl,sm.pos])
    (by linarith only [rr,br,al,ll,two_le_pi,sm.tiny])
  subst k
  exact ⟨j,abs_le.mpr ⟨by linarith only [l,al,ll],by linarith only [u,br,rr]⟩⟩

include B in
theorem displacement (sm : Small r h) (t : ℝ) :
    dist (M.F (direction t)) (direction t) ≤ 11*h := by
  obtain ⟨k,le⟩ := B.local_lift sm t
  have up := (upper _ _).trans le
  rw [← zsmul_eq_mul,periodic.sub_zsmul_eq] at up
  exact (dist_triangle _ (direction (B.A t)) _).trans (by linarith only [B.agrees t,sm.le,up])

end Match
end Move
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
