import KiwiLean.P5a.LaunchPrice
import KiwiLean.P5a.CrossingBarrier

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

/-- d=false is the left edge, d=true the right edge. -/
def side (d : Bool) (x : Proposal) : ℝ := if d then x.2 else x.1

def fund (R b τ : ℝ) (u : ℕ) (d : Bool) (s : State) :=
  if remain s = u+1 then strip b τ (side d (sk R s)) else 0

def drawing (R b : ℝ) (u : ℕ) (d : Bool) (s : State) :=
  remain s = u+1 ∧ ¬ live s.1 ∧ side d (sk R s) ≤ b

def wide (τ : ℝ) := {p : Proposal | τ ≤ p.1 ∧ τ ≤ p.2}

variable {u : ℕ} {d : Bool} {b τ : ℝ} {a x : Proposal}

theorem side_pos (d : Bool) (hx : live x) : 0 < side d x := by
  cases d
  · exact hx.1
  · exact hx.2

theorem side_meas (d : Bool) : Measurable (side d) := by
  cases d
  · exact measurable_fst
  · exact measurable_snd

theorem sk_meas (R : ℝ) : Measurable (sk R) := by
  have hs : Measurable (id : State → State) := measurable_id
  exact Measurable.ite (measurable_live hs.snd.fst) hs.snd.fst measurable_const

theorem remain_meas : Measurable remain := by
  have hs : Measurable (id : State → State) := measurable_id
  exact Measurable.ite (measurable_live hs.snd.fst) (hs.snd.snd.add_const 1) hs.snd.snd

theorem fund_meas (R b τ : ℝ) (u : ℕ) (d : Bool) : Measurable (fund R b τ u d) := by
  have hs : Measurable (strip b τ) := by unfold strip; fun_prop
  exact Measurable.ite (measurableSet_eq_fun remain_meas measurable_const)
    (hs.comp ((side_meas d).comp (sk_meas R))) measurable_const

theorem draw_meas (R b : ℝ) (u : ℕ) (d : Bool) :
    MeasurableSet {s : State | drawing R b u d s} :=
  (measurableSet_eq_fun remain_meas measurable_const).inter
    ((measurable_live measurable_fst).compl.inter
      (measurableSet_le ((side_meas d).comp (sk_meas R)) measurable_const))

theorem fund_bounds (hr : 0 < R) (hb : 0 ≤ b) (τ : ℝ) (u : ℕ) (d : Bool) (s : State) :
    0 ≤ fund R b τ u d s ∧ fund R b τ u d s ≤ b^2 + τ^2 := by
  unfold fund
  split
  · have H := strip_range (δ := τ) hb (side_pos d (sk_live s hr)).le
    exact ⟨(sq_nonneg _).trans H.1,H.2⟩
  · exact ⟨le_rfl,by positivity⟩

theorem remain_step (R : ℝ) (s : State) (p : Proposal) (t : ℝ) :
    remain (evolve R s p t) ≤ remain s := by
  by_cases h : active s
  · rw [left_remain h,evolve,ite_eq_left h,remain]
    split
    · exact le_rfl
    · exact Nat.le_succ _
  · rw [evolve,ite_eq_right h]

theorem after_fund (h : feasible x) (hw : x.1+x.2 = 2*R)
    (b τ : ℝ) (u : ℕ) (d : Bool) (a : Proposal) :
    fund R b τ u d (a,x,u) = alive (2*R) b τ (side d x) := by
  by_cases hx : live x
  · have h₁ := hx.1
    have h₂ := hx.2
    have he : ¬ (side d x = 0 ∨ side d x = 2*R) := by
      rintro (he|he) <;> cases d <;> simp [side] at he <;> linarith
    simp [fund,remain,sk,hx,alive,he]
  · have hz : x.1 = 0 ∨ x.2 = 0 := by
      by_contra! hne
      exact hx ⟨lt_of_le_of_ne h.1 (Ne.symm hne.1),lt_of_le_of_ne h.2 (Ne.symm hne.2)⟩
    have he : side d x = 0 ∨ side d x = 2*R := by
      cases d
      · change x.1 = 0 ∨ x.1 = 2*R
        rcases hz with he|he
        · exact Or.inl he
        · exact Or.inr (by linarith)
      · change x.2 = 0 ∨ x.2 = 2*R
        rcases hz with he|he
        · exact Or.inr (by linarith)
        · exact Or.inl he
    simp [fund,remain,hx,alive,he]

theorem launch_average (ha : live a) (hx : live x) (hw : x.1+x.2 = 2*R)
    (b τ : ℝ) (u : ℕ) (d : Bool) :
    (∫ t, fund R b τ u d (after a x u (roll a x t)) ∂unitLaw) =
      launch (2*R) b τ (side d x) (side d (clipped a x)) (side (!d) (clipped a x)) := by
  let F (y : ℝ) := alive (2*R) b τ (side d (move x y))
  have hm : Measurable F := by
    have h : Measurable (fun y => side d (move x y)) :=
      (side_meas d).comp (by unfold move; fun_prop)
    have h' : Measurable (strip b τ) := by unfold strip; fun_prop
    exact Measurable.ite ((measurableSet_eq_fun h measurable_const).union
      (measurableSet_eq_fun h measurable_const)) measurable_const (h'.comp h)
  have he (t : ℝ) : fund R b τ u d (after a x u (roll a x t)) = F (roll a x t) := by
    have hf : feasible (move x (roll a x t)) := (valid_after ha hx u t).2.1
    exact after_fund hf (by simp only [move]; linarith) b τ u d _
  simp_rw [he]
  rw [one_quote ha hx hm]
  cases d
  · simp [quote,F,move,side,launch,gamble,sub_eq_add_neg]
  · simp [quote,F,move,side,launch,gamble,add_comm]

theorem clipped_side (a x : Proposal) (d : Bool) :
    side d (clipped a x) = min (side d a) (side d x) := by cases d <;> rfl

open scoped Classical in
theorem launch_pay (ha : live a) (hx : live x) (hw : x.1+x.2 = 2*R)
    (hb : 0 ≤ b) (hτ : 0 < τ) (u : ℕ) (d : Bool) :
    (∫ t, fund R b τ u d (after a x u (roll a x t)) ∂unitLaw) ≤
      strip b τ (side d x) - (if side d x ≤ b ∧ a ∈ wide τ then τ^2/2 else 0) := by
  rw [launch_average ha hx hw,clipped_side,clipped_side]
  have hl := lt_min (side_pos d ha) (side_pos d hx)
  have hu := lt_min (side_pos (!d) ha) (side_pos (!d) hx)
  split
  next h =>
    have hleft : τ ≤ side d a := by cases d; exact h.2.1; exact h.2.2
    have hright : τ ≤ side (!d) a := by cases d; exact h.2.2; exact h.2.1
    refine launch_drop h.1 hτ hl hu (min_le_right _ _) ?_ ?_
    · intro he
      have hh : side d x ≤ side d a := by
        by_contra! h'
        rw [min_eq_left h'.le] at he
        exact hleft.not_gt he
      rw [min_eq_right hh,sub_self]
    · intro he
      have hh : side (!d) x ≤ side (!d) a := by
        by_contra! h'
        rw [min_eq_left h'.le] at he
        exact hright.not_gt he
      rw [min_eq_right hh]
      cases d
      · exact hw
      · exact (add_comm _ _).trans hw
  next =>
    rw [sub_zero]
    exact launch_le hb hl hu (min_le_right _ _)

end
end KiwiLean.P5a.Crossing.Dual.Launch