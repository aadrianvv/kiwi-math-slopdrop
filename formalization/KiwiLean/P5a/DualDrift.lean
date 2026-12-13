import KiwiLean.P5a.DualState

/-! A bounded Lyapunov function for the full two-clock path. Its
drift is positive at every live event, not only on renewal of the
observation gap. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {s : State} {a b p : Proposal} {R M : ℝ} {N : ℕ}

theorem fresh_gain (ha : live a) (hb : live b) (R M : ℝ) (k : ℕ) :
    charge M a - area b - (k:ℝ)*(R^2+M^2) ≤
      ∫ t, potential R M (after a b k (roll a b t)) ∂unitLaw := by
  let A : Gap := ⟨a.1,a.2,ha.1,ha.2⟩
  let B : Gap := ⟨b.1,b.2,hb.1,hb.2⟩
  let w : ℝ := if a.1 + a.2 ≤ 2*M then 1 else 0
  let f (y : ℝ) := w * A.residual y - B.residual y - (k:ℝ)*(R^2+M^2)
  have he (y : ℝ) : potential R M (after a b k y) = f y := by
    change charge M (move a y) - area (move b y) - (k:ℝ)*(R^2+M^2) = _
    rw [move_charge]
    rfl
  have hm : Measurable f := by unfold f Gap.residual; fun_prop
  have hw : w ≤ 1 := by unfold w; split <;> norm_num
  have hg := A.charged_cost B hw
  have hc : charge M a = w * A.variance := by
    unfold charge w
    split <;> simp [Gap.variance,A,area]
  have hf : (A.meet B).average f =
      (A.meet B).average (fun y ↦ w * A.residual y) -
      (A.meet B).average B.residual - (k:ℝ)*(R^2+M^2) := by
    have hh := (add_pos (A.meet B).left (A.meet B).right).ne'
    unfold Gap.average f
    field_simp
    ring
  simp_rw [he]
  change charge M a - B.variance - (k:ℝ)*(R^2+M^2) ≤ ∫ t, f (A.step B t) ∂unitLaw
  rw [hc,A.step_average B hm,hf]
  linarith only [hg,(A.shared_cost B).2]

open Classical in
theorem evolve_gain (hs : valid s) (hr : 0 < R) (hp : live p) (M : ℝ) :
    potential R M s + (if active s then charge M p else 0) ≤
      ∫ t, potential R M (evolve R s p t) ∂unitLaw := by
  classical
  by_cases h : active s
  · simp only [evolve,ite_eq_left h]
    exact (reset_gain hs h hp R M).trans
      (fresh_gain (obs_live _ hp) (sk_live _ hr) R M (left s))
  · simp only [evolve,ite_eq_right h,add_zero,integral_const,probReal_univ,one_smul]
    exact le_rfl

def bounded (R : ℝ) (N : ℕ) (s : State) : Prop :=
  valid s ∧ s.2.1.1 + s.2.1.2 ≤ 2*R ∧ s.2.2 ≤ N

theorem initial_bounded (hr : 0 < R) (N : ℕ) : bounded R N (initial N) :=
  ⟨initial_valid N,by simp [initial]; positivity,le_rfl⟩

theorem evolve_bounded (hs : bounded R N s) (hr : 0 < R) (hp : live p) (t : ℝ) :
    bounded R N (evolve R s p t) := by
  refine ⟨evolve_valid hs.1 hr hp t,?_⟩
  unfold evolve
  split
  · have hb : (sk R s).1 + (sk R s).2 ≤ 2*R := by
      unfold sk
      split
      · exact hs.2.1
      · exact le_of_eq (by simp [two_mul])
    have he (y : ℝ) : (move (sk R s) y).1 + (move (sk R s) y).2 ≤ 2*R := by
      change (sk R s).1 + y + ((sk R s).2 - y) ≤ _
      linarith only [hb]
    have hn : left s ≤ N := by
      unfold left
      split
      · exact hs.2.2
      · exact (Nat.sub_le _ _).trans hs.2.2
    exact ⟨he _,hn⟩
  · exact hs.2

theorem potential_bound (hs : bounded R N s) (M : ℝ) :
    ‖potential R M s‖ ≤ M^2 + R^2 + N*(R^2+M^2) := by
  rw [Real.norm_eq_abs,abs_le]
  have hh : area s.2.1 ≤ R^2 := by
    have he := (charge_bounds R hs.1.2.1).2
    rwa [charge,ite_eq_left hs.2.1] at he
  have hn := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hs.2.2)
    (by positivity : 0 ≤ R^2+M^2)
  constructor
  · unfold potential
    linarith only [hh,hn,(charge_bounds M hs.1.1).1,sq_nonneg M]
  · exact (potential_upper hs.1 R M).trans
      ((le_add_of_nonneg_right (sq_nonneg R)).trans (le_add_of_nonneg_right (by positivity)))

#print axioms fresh_gain
#print axioms evolve_gain
#print axioms evolve_bounded
end
end KiwiLean.P5a.Crossing.Dual
