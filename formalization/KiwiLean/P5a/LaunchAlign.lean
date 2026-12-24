import KiwiLean.P5a.LaunchMass

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

/-- Number of observed walk increments actually settled by event i. -/
def ticket (R : ℝ) (N i : ℕ) (ω : Tape) := (logbook R N i ω).2.2.1

theorem ticket_step (R : ℝ) (N i : ℕ) (ω : Tape) :
    ticket R N i ω ≤ ticket R N (i+1) ω ∧
    ticket R N (i+1) ω ≤ ticket R N i ω + 1 ∧
    (¬ live (logbook R N (i+1) ω).1 → ticket R N (i+1) ω = ticket R N i ω + 1) := by
  let x := logbook R N i ω
  let a := usePair x (proposal i ω)
  let r := move a (roll a (clip R (path R N i ω) a) (toss i ω))
  have he : logbook R N (i+1) ω = record (origin x (proposal i ω)) x.2.2.1 x.2.2.2 r := rfl
  unfold ticket
  rw [he,record]
  split
  next h => exact ⟨le_rfl,Nat.le_succ _,fun h' => (h' h).elim⟩
  next => exact ⟨Nat.le_succ _,le_rfl,fun _ => rfl⟩

theorem ticket_mono (R : ℝ) (N : ℕ) (ω : Tape) (h : i ≤ j) :
    ticket R N i ω ≤ ticket R N j ω := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans (ticket_step _ _ _ _).1

theorem ticket_le (R : ℝ) (N i : ℕ) (ω : Tape) : ticket R N i ω ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (ticket_step _ _ _ _).2.1.trans (Nat.succ_le_succ ih)

theorem path_valid (hr : 0 < R) (N : ℕ) (hp : ∀ i, live (proposal i ω)) (i : ℕ) :
    valid (path R N i ω) := by
  induction i with
  | zero => exact initial_valid N
  | succ i ih => exact evolve_valid ih hr (hp i) _

theorem flight_settled (hr : 0 < R) (hp : ∀ i, live (proposal i ω))
    (hf : flight k (path R N j ω)) : ¬ live (logbook R N j ω).1 := by
  rw [logbook_sync _ _ _ _ (Or.inl hf.2)]
  exact (path_valid hr N hp j).2.2.resolve_right (not_not.mpr hf.2)

theorem ticket_strict (hr : 0 < R) (hp : ∀ i, live (proposal i ω))
    (hf : flight k (path R N j ω)) (h : i < j) : ticket R N i ω < ticket R N j ω := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt h))
  rw [(ticket_step _ _ _ _).2.2 (flight_settled hr hp hf)]
  exact Nat.lt_succ_of_le (ticket_mono _ _ _ (Nat.le_of_lt_succ h))

/-- The selected hits are genuine observations of the coupled walk,
not skeleton-only events or positions of a pending observation. -/
theorem hit_align (hr : 0 < R) (hp : ∀ i, live (proposal i ω))
    (ht : ∃ n, ¬ active (path R N n ω)) {w : ℕ → Bool} (hw : ω ∈ spells R N w)
    {J : Set ℝ} (hh : ω ∈ hit R N k J i) :
    ticket R N i ω < time R N ω ∧
      walk (output R N ω) (ticket R N i ω) - site R N w (k+1) ∈ J := by
  have ha : active (path R N i ω) := Or.inl hh.1.2
  have hi := ((stopping ht).2 i).mp ha
  have hx := (same_path hr N hp i hi.le).2
  have hy : remain (path R N i ω) = k+1 := by rw [remain,ite_eq_left hh.1.2,hh.1.1]
  rw [gap,ite_eq_right (flight_settled hr hp hh.1),add_zero,
    (tracks hw i hi.le).2.2,hy] at hx
  refine ⟨(ticket_le _ _ _ _).trans_lt hi,?_⟩
  unfold ticket
  rw [hx,add_sub_cancel_left]
  exact hh.2

theorem order_hits (hr : 0 < R) (hp : ∀ i, live (proposal i ω))
    {l : ℕ} (h : l < k) {J K : Set ℝ}
    (hi : ω ∈ hit R N k J i) (hj : ω ∈ hit R N l K j) :
    ticket R N i ω < ticket R N j ω := by
  refine ticket_strict hr hp hj.1 ?_
  by_contra! hji
  have he := counter_mono (R := R) (N := N) (ω := ω) hji
  rw [hi.1.1,hj.1.1] at he
  exact h.not_ge he

end
end KiwiLean.P5a.Crossing.Dual.Launch