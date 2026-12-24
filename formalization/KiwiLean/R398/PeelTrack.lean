import KiwiLean.R398.PeelTurn

/-!
# Accumulating one common lifted path up to first exit

The time coordinate telescopes. Each queried bit chooses one edge of
the binary tree, giving the same signed w and elapsed time for the tip,
both auxiliary triples and the true other mark.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

def Reached (u w t : ℝ) := u ≤ |w| ∨ u^2 ≤ t

theorem not_reached {u w t : ℝ} (h : ¬Reached u w t) : |w| ≤ u ∧ t ≤ u^2 :=
  ⟨le_of_not_ge (fun e => h (Or.inl e)),le_of_not_ge (fun e => h (Or.inr e))⟩

theorem not_reached_zero {u : ℝ} (up : 0 < u) (z : State) : ¬Reached u 0 (dt z z) := by
  simp [Reached,dt,up.not_ge,(sq_pos_of_pos up).not_ge]

structure Track (z : State) (Q R : Quad) (y : State) (q r : Quad) (u w : ℝ) : Prop where
  tip : |w| ≤ 2*u
  time : dt z y ≤ 2*u^2
  last : Reached u w (dt z y) → Exit u w (dt z y)
  other : Transport u z.angle (y.angle-w) (dt z y)
  reg : ∀ k, Transport u (Q.offsets k) (q.offsets k + w) (dt z y)
  sk : ∀ k, Transport u (R.offsets k) (r.offsets k + w) (dt z y)

theorem Track.start {u : ℝ} (up : 0 < u) (z : State) (Q R : Quad) :
    Track z Q R z Q R u 0 := by
  refine ⟨by rw [abs_zero];positivity,by rw [dt,sub_self];positivity,
    fun h => (not_reached_zero up z h).elim,?_,?_,?_⟩
  · rw [sub_zero,dt,sub_self];exact .start
  · intro k;rw [add_zero,dt,sub_self];exact .start
  · intro k;rw [add_zero,dt,sub_self];exact .start

theorem Track.next {ι : Type} {X : ι → Frame} {marked : ι → Quad → Quad → Prop}
    {i : ι} {z : State} {Q R q r : Quad} {u w : ℝ}
    (h : Track z Q R (X i).state q r u w) (before : ¬Reached u w (dt z (X i).state))
    (tiny : u ≤ 1/100) (s : Turn X marked i q r u) (c : Bool) :
    Track z Q R (X (s.next c)).state (s.first c) (s.second c) u (w+(s.arc c).tip) := by
  obtain ⟨tip,time⟩ := not_reached before
  have clock : dt z (X (s.next c)).state = dt z (X i).state +
      dt (X i).state (X (s.next c)).state := by unfold dt;ring
  have inc := (s.arc c).step
  have tol := (s.arc c).clock
  refine ⟨(abs_add_le _ _).trans (by linarith only [tip,inc]),
    by linarith only [clock,time,tol],?_,?_,?_,?_⟩
  · intro hit
    exact ⟨hit,w,dt z (X i).state,tip,time,by rwa [add_sub_cancel_left],
      by linarith only [clock,tol]⟩
  · have st := (s.arc c).rebase_other (s.other c) tiny (by rwa [abs_neg] : |-w| ≤ u)
    rw [clock,show (X (s.next c)).state.angle-(w+(s.arc c).tip) =
      (X (s.next c)).state.angle-(s.arc c).tip + -w by ring]
    exact h.other.next st
  · intro k
    rw [clock,show (s.first c).offsets k + (w+(s.arc c).tip) =
      (s.first c).offsets k + (s.arc c).tip + w by ring]
    exact (h.reg k).next ((s.arc c).rebase abs_one (s.reg c k) tiny tip)
  · intro k
    rw [clock,show (s.second c).offsets k + (w+(s.arc c).tip) =
      (s.second c).offsets k + (s.arc c).tip + w by ring]
    exact (h.sk k).next ((s.arc c).rebase abs_one (s.sk c k) tiny tip)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
