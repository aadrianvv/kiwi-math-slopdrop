import KiwiLean.P5e.TubeElbow
import KiwiLean.P5e.TubeSupport

namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces MeasureTheory
noncomputable section

/-- Exit toward the first coordinate, even when the entry point is not fixed.
The negative second coordinate keeps the first leg outside the quadrant. -/
def horizontal (z : Plane) (L D : ℝ) :=
  elbow z (L+2,-D) (L+2,D)

theorem horizontal_geometry {w : WalkPath 2} {z : Plane} {L D : ℝ}
    (hD : 1 ≤ D) (hz : z.2 ≤ -1) (hL : 0 ≤ L)
    (hw : w ∈ follows (horizontal z L D) (1/2)) :
    (0 ≤ (z + axes (w 1)).1 ∧ 0 ≤ (z + axes (w 1)).2) ∧
      ∀ t : ↥unitInterval, 0 ≤ (z + axes (w t)).2 → L ≤ (z + axes (w t)).1 := by
  have hc (t : ↥unitInterval) :
      |(axes (w t)).1 - (horizontal z L D t).1| ≤ 1/2 ∧
        |(axes (w t)).2 - (horizontal z L D t).2| ≤ 1/2 := by
    exact max_le_iff.mp (by simpa only [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub,
      Prod.snd_sub] using hw t)
  have he : z + horizontal z L D 1 = ((L+2,D) : Plane) := elbow_one _ _ _
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add] at hx hy ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith [(abs_le.mp (hc 1).1).1]
  · linarith [(abs_le.mp (hc 1).2).1]
  intro t ht
  rcases le_total (t : ℝ) (1/2) with hu | hu
  · have hh := congrArg Prod.snd (elbow_first z ((L+2,-D) : Plane)
      ((L+2,D) : Plane) t hu)
    change z.2 + (horizontal z L D t).2 =
      (1-2*(t:ℝ))*z.2 + (2*(t:ℝ))*(-D) at hh
    have ha : 0 ≤ 1 - 2*(t:ℝ) := by linarith
    have hb : 0 ≤ 2*(t:ℝ) := mul_nonneg (by norm_num) t.property.1
    have hneg : z.2 + (horizontal z L D t).2 ≤ -1 := by
      rw [hh]
      nlinarith [mul_le_mul_of_nonneg_left hz ha,
        mul_le_mul_of_nonneg_left (show -D ≤ -1 by linarith) hb]
    have hn' := (abs_le.mp (hc t).2).2
    exact False.elim (by linarith)
  · have hh := congrArg Prod.fst (elbow_second z ((L+2,-D) : Plane)
      ((L+2,D) : Plane) t hu)
    change z.1 + (horizontal z L D t).1 =
      (2-2*(t:ℝ))*(L+2) + (2*(t:ℝ)-1)*(L+2) at hh
    rw [show (2-2*(t:ℝ))*(L+2) + (2*(t:ℝ)-1)*(L+2) = L+2 by ring] at hh
    linarith [(abs_le.mp (hc t).1).1]

/-- A measurable two-variable target for use after a random stop. -/
def elbowTube (u v : Plane) (e : ℝ) : Set (Plane × WalkPath 2) :=
  {p | p.2 ∈ follows (elbow p.1 u v) e}

theorem elbowTube_meas (u v : Plane) (e : ℝ) : MeasurableSet (elbowTube u v e) := by
  change MeasurableSet {p : Plane × WalkPath 2 | ∀ t : ↥unitInterval,
    ‖axes (p.2 t) - elbow p.1 u v t‖ ≤ e}
  rw [Set.ofPred_forall]
  refine (isClosed_iInter fun t => isClosed_le ?_ continuous_const).measurableSet
  have hw : Continuous (fun p : Plane × WalkPath 2 => axes (p.2 t)) :=
    axes.continuous.comp ((continuous_eval_const t).comp continuous_snd)
  have he : Continuous (fun p : Plane × WalkPath 2 => elbow p.1 u v t) := by
    unfold elbow
    fun_prop
  exact (hw.sub he).norm

theorem elbowTube_support (u v : Plane) (e K : ℝ) (he : 0 < e) (hK : 0 ≤ K) :
    ∃ c > (0:ℝ), ∀ z : Plane, ‖z‖ ≤ K →
      c ≤ (wiener unitCov : Measure (WalkPath 2)).real
        (Prod.mk z ⁻¹' elbowTube u v e) := by
  let M := 2 * (‖u‖ + K + ‖v-u‖)
  have hM : 0 ≤ M := by positivity
  obtain ⟨c,hc,h⟩ := support hM he
  refine ⟨c,hc,fun z hz => ?_⟩
  have hc' := elbow_curve z u v
  have hr : 2 * (‖u-z‖ + ‖v-u‖) ≤ M := by
    have := (norm_sub_le u z).trans (add_le_add (show ‖u‖ ≤ ‖u‖ from le_rfl) hz)
    dsimp [M]
    linarith
  apply h (elbow z u v)
  exact ⟨hc'.1,fun t s => (hc'.2 t s).trans (mul_le_mul_of_nonneg_right hr dist_nonneg)⟩

#print axioms horizontal_geometry
#print axioms elbowTube_support
end
end KiwiLean.P5e.Tube
