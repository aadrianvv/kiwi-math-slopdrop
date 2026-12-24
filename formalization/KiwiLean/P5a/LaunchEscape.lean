import KiwiLean.P5a.LaunchHazard

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {u : ℕ} {d : Bool} {x : Proposal}

def escape (x : Proposal) := {v : ℝ | ¬live (move x v)}

def due (R : ℝ) (u : ℕ) (d : Bool) (s : State) (p : Proposal) :=
  if drawing R (cap R (side d p)) u d s then hazard R (cap R (side (!d) p)) d s else 0

def base (u : ℕ) (s : State) := remain s = u+1 ∧ ¬ live s.1

theorem escape_meas (x : Proposal) : MeasurableSet (escape x) :=
  (measurable_live (a := move x) (by unfold move; fun_prop)).compl

theorem sk_width (hw : width R s) : (sk R s).1 + (sk R s).2 = 2*R := by
  unfold sk
  split
  · exact hw (by assumption)
  · simp [two_mul]

theorem due_bounds (hr : 1 ≤ R) (hp : live p) (u : ℕ) (d : Bool) (s : State) :
    0 ≤ due R u d s p ∧ due R u d s p ≤ 1 := by
  unfold due
  split
  · exact hazard_bounds (by linarith) (one_pos.trans_le (cap_one hr (side_pos (!d) hp))) d s
  · simp

theorem due_share (hr : 1 ≤ R) (hp : live p) (hw : width R s)
    (hu : base u s) (d : Bool) (v : ℝ)
    (he : v ∈ escape (sk R s) →
      side d (clipped p (sk R s)) = side d (sk R s)) :
    side (!d) (clipped p (sk R s)) * (escape (sk R s)).indicator (1 : ℝ → ℝ) v /
      (side d (clipped p (sk R s)) + side (!d) (clipped p (sk R s))) ≤ due R u d s p := by
  by_cases hv : v ∈ escape (sk R s)
  · have hx := sk_live s (show 0 < R by linarith)
    have hsum : side d (sk R s) + side (!d) (sk R s) = 2*R := by
      cases d
      · exact sk_width hw
      · exact (add_comm _ _).trans (sk_width hw)
    have hy := side_pos (!d) hx
    have hz := side_pos d hx
    have hd := he hv
    have hc : side d (sk R s) ≤ cap R (side d p) := by
      rw [clipped_side] at hd
      exact le_min (by linarith [min_le_left (side d p) (side d (sk R s))]) (by linarith)
    have hb : drawing R (cap R (side d p)) u d s := ⟨hu.1,hu.2,hc⟩
    rw [indicator_of_mem hv,Pi.one_apply,mul_one,hd,due,ite_eq_left hb,hazard,clipped_side]
    have h₁ := lt_min (side_pos (!d) hp) hy
    have h₂ : min (side (!d) p) (side (!d) (sk R s)) ≤ cap R (side (!d) p) :=
      le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
    apply (div_le_div_iff₀ (add_pos hz h₁) (add_pos hz (h₁.trans_le h₂))).mpr
    nlinarith [mul_le_mul_of_nonneg_right h₂ hz.le]
  · rw [indicator_of_notMem hv,mul_zero,zero_div]
    exact (due_bounds hr hp u d s).1

theorem due_exit (hr : 1 ≤ R) (hp : live p) (hw : width R s) (hu : base u s) :
    (∫ t, (escape (sk R s)).indicator (1 : ℝ → ℝ) (roll p (sk R s) t) ∂unitLaw) ≤
      due R u false s p + due R u true s p := by
  have hx := sk_live s (show 0 < R by linarith)
  have hc : live (clipped p (sk R s)) :=
    ⟨lt_min hp.1 hx.1,lt_min hp.2 hx.2⟩
  let a := clipped p (sk R s)
  have hl : -a.1 ∈ escape (sk R s) → a.1 = (sk R s).1 := by
    intro he
    refine le_antisymm (min_le_right _ _) (le_of_not_gt fun h => ?_)
    exact he ⟨by change 0 < (sk R s).1 + -a.1; linarith,
      by change 0 < (sk R s).2 - -a.1; linarith [hx.2,show 0 < a.1 from hc.1]⟩
  have hh : a.2 ∈ escape (sk R s) → a.2 = (sk R s).2 := by
    intro he
    refine le_antisymm (min_le_right _ _) (le_of_not_gt fun h => ?_)
    exact he ⟨add_pos hx.1 hc.2,sub_pos.mpr h⟩
  have h₁ := due_share hr hp hw hu false (-a.1) hl
  have h₂ := due_share hr hp hw hu true a.2 hh
  change a.1 * _ / (a.2 + a.1) ≤ _ at h₂
  rw [add_comm a.2 a.1] at h₂
  rw [one_quote hp hx (measurable_one.indicator (escape_meas _)),quote,add_div]
  exact add_le_add h₁ h₂

end
end KiwiLean.P5a.Crossing.Dual.Launch