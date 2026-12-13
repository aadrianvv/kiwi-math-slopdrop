import KiwiLean.P5a.DualMeasurable

/-! Fairness of a full skeleton word. The next outcome prescribed by
the word is indexed by the number of unlaunched crossings, so the
word is read backwards from N-1 to zero. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

def share (d : Bool) (p : Proposal) : ℝ :=
  (if d then p.1 else p.2) / (p.1+p.2)

open Classical in
def forecast (w : ℕ → Bool) (s : State) : ℝ :=
  (1/2:ℝ)^s.2.2 * (if live s.2.1 then share (w s.2.2) s.2.1 else 1)

def good (w : ℕ → Bool) (s z : State) : Prop :=
  ¬ active s ∨ live z.2.1 ∨ (if w z.2.2 then z.2.1.2 else z.2.1.1) = 0

variable {p a b : Proposal} {R : ℝ} {s : State}

theorem forecast_bound (w : ℕ → Bool) (s : State) :
    0 ≤ forecast w s ∧ forecast w s ≤ 1 := by
  have hh : (1/2:ℝ)^s.2.2 ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  unfold forecast
  split
  next h =>
    have h₁ := h.1
    have h₂ := h.2
    have he : 0 ≤ share (w s.2.2) s.2.1 ∧ share (w s.2.2) s.2.1 ≤ 1 := by
      unfold share
      split <;> exact ⟨by positivity, (div_le_one (add_pos h₁ h₂)).mpr (by linarith)⟩
    exact ⟨mul_nonneg (by positivity) he.1,(mul_le_of_le_one_right (by positivity) he.2).trans hh⟩
  next => rw [mul_one]; exact ⟨by positivity,hh⟩

theorem share_average (ha : live a) (hb : live b) (d : Bool) (c : ℝ) :
    (∫ t, c * share d (move b (roll a b t)) ∂unitLaw) = c * share d b := by
  let A : Gap := ⟨a.1,a.2,ha.1,ha.2⟩
  let B : Gap := ⟨b.1,b.2,hb.1,hb.2⟩
  let f (y : ℝ) := c * share d (move b y)
  have hm : Measurable f := by cases d <;> simp [f,share,move] <;> fun_prop
  change (∫ t, f (A.step B t) ∂unitLaw) = _
  rw [A.step_average B hm]
  have h₁ := (add_pos (A.meet B).left (A.meet B).right).ne'
  have h₂ := (add_pos hb.1 hb.2).ne'
  cases d <;> simp [Gap.average,f,share,move] <;> field_simp <;> ring

open Classical in
theorem forecast_move (w : ℕ → Bool) (hs : active s) (k : ℕ) (a : Proposal)
    (hb : live b) (y : ℝ) (hy : feasible (move b y)) :
    (if good w s (after a b k y) then forecast w (after a b k y) else 0) =
      (1/2:ℝ)^k * share (w k) (move b y) := by
  classical
  have hpos : 0 < (move b y).1 + (move b y).2 := by simp [move,add_pos hb.1 hb.2]
  simp only [good,after,forecast]
  by_cases h : live (move b y)
  · simp [h]
  have hh : (move b y).1 = 0 ∨ (move b y).2 = 0 := by
    rcases hy.1.eq_or_lt with hl | hl
    · exact .inl hl.symm
    exact .inr (hy.2.eq_or_lt.resolve_right (fun hr ↦ h ⟨hl,hr⟩)).symm
  rcases hh with he | he
  · rw [he,zero_add] at hpos
    rcases Bool.eq_false_or_eq_true (w k) with hw | hw <;> simp [hw,hs,h,share,he,hpos.ne']
  · rw [he,add_zero] at hpos
    rcases Bool.eq_false_or_eq_true (w k) with hw | hw <;> simp [hw,hs,h,share,he,hpos.ne']

open Classical in
theorem forecast_step (w : ℕ → Bool) (hr : 0 < R) (hp : live p) (s : State) :
    (∫ t, if good w s (evolve R s p t) then forecast w (evolve R s p t) else 0
      ∂unitLaw) = forecast w s := by
  classical
  by_cases hs : active s
  · have ha := obs_live s hp
    have hb := sk_live s hr
    have he (t : ℝ) : (if good w s (evolve R s p t) then forecast w (evolve R s p t) else 0) =
        (1/2:ℝ)^(left s) * share (w (left s)) (move (sk R s) (roll (obs s p) (sk R s) t)) := by
      rw [evolve,ite_eq_left hs]
      exact forecast_move w hs _ _ hb _ (valid_after ha hb (left s) t).2.1
    simp_rw [he]
    rw [share_average ha hb]
    by_cases h : live s.2.1
    · simp [forecast,sk,left,h]
    · have hpos : 0 < s.2.2 := hs.resolve_left h
      have hh : ∀ d, share d (R,R) = 1/2 := by
        intro d
        cases d <;> simp [share] <;> field_simp <;> ring
      rw [left,ite_eq_right h,sk,ite_eq_right h,hh,forecast,ite_eq_right h,mul_one,
        ← pow_succ,Nat.sub_add_cancel hpos]
  · simp [good,evolve,hs]

#print axioms forecast_step
end
end KiwiLean.P5a.Crossing.Dual
