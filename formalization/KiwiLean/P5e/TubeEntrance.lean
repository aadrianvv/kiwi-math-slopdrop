import KiwiLean.P5e.TubeExit

namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces MeasureTheory
noncomputable section

def enter (z : Plane) (D : ℝ) :=
  elbow z (-D,-D) (D,-D)

/-- A uniformly narrow tube steers a compact surviving start into the
desired ball without ever crossing the target quadrant. -/
theorem enter_geometry {w : WalkPath 2} {z : Plane} {a D e : ℝ}
    (hD : a ≤ D) (he : e < a) (hz : min z.1 z.2 ≤ -a)
    (hw : w ∈ follows (enter z D) e) :
    ‖(z + axes (w 1)) - ((D,-D) : Plane)‖ ≤ e ∧
      ∀ t : ↥unitInterval, min (z + axes (w t)).1 (z + axes (w t)).2 < 0 := by
  have hc (t : ↥unitInterval) :
      |(axes (w t)).1 - (enter z D t).1| ≤ e ∧
        |(axes (w t)).2 - (enter z D t).2| ≤ e := by
    exact max_le_iff.mp (by simpa only [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub,
      Prod.snd_sub] using hw t)
  have heq : z + enter z D 1 = ((D,-D) : Plane) := elbow_one _ _ _
  refine ⟨?_, ?_⟩
  · rw [← heq, add_sub_add_left_eq_sub]
    exact hw 1
  intro t
  rcases le_total (t:ℝ) (1/2) with ht | ht
  · have h₁ : 0 ≤ (1-2*(t:ℝ)) := by linarith
    have h₂ : 0 ≤ (2*(t:ℝ)) := mul_nonneg (by norm_num) t.property.1
    have hh := elbow_first z ((-D,-D) : Plane) ((D,-D) : Plane) t ht
    rcases min_le_iff.mp hz with hj | hj
    · have hp := congrArg Prod.fst hh
      change z.1 + (enter z D t).1 = (1-2*(t:ℝ))*z.1 + (2*(t:ℝ))*(-D) at hp
      refine (min_le_left _ _).trans_lt ?_
      change z.1 + (axes (w t)).1 < 0
      nlinarith [mul_le_mul_of_nonneg_left hj h₁,
        mul_le_mul_of_nonneg_left (neg_le_neg hD) h₂, (abs_le.mp (hc t).1).2]
    · have hp := congrArg Prod.snd hh
      change z.2 + (enter z D t).2 = (1-2*(t:ℝ))*z.2 + (2*(t:ℝ))*(-D) at hp
      refine (min_le_right _ _).trans_lt ?_
      change z.2 + (axes (w t)).2 < 0
      nlinarith [mul_le_mul_of_nonneg_left hj h₁,
        mul_le_mul_of_nonneg_left (neg_le_neg hD) h₂, (abs_le.mp (hc t).2).2]
  · have hp := congrArg Prod.snd (elbow_second z ((-D,-D) : Plane) ((D,-D) : Plane) t ht)
    change z.2 + (enter z D t).2 = (2-2*(t:ℝ))*(-D) + (2*(t:ℝ)-1)*(-D) at hp
    rw [show (2-2*(t:ℝ))*(-D) + (2*(t:ℝ)-1)*(-D) = -D by ring] at hp
    refine (min_le_right _ _).trans_lt ?_
    change z.2 + (axes (w t)).2 < 0
    linarith [(abs_le.mp (hc t).2).2]

#print axioms enter_geometry
end
end KiwiLean.P5e.Tube
