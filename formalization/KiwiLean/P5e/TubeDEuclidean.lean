import KiwiLean.P5e.TubeDSupport

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev ground (d : ℕ) : Ambient d →L[ℝ] VectorD d :=
  (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

def course (a : ↥unitInterval → Ambient d) (ε : ℝ) :=
  {w : Piece d | ∀ t, ‖toEuclidean d (w t)-a t‖ ≤ ε}

theorem course_graph {g : VectorD d → ↥unitInterval → Ambient d}
    (hg : ∀ t, Continuous (fun z => g z t)) (ε : ℝ) :
    MeasurableSet {z : VectorD d × Piece d | z.2 ∈ course (g z.1) ε} := by
  change MeasurableSet {z : VectorD d × Piece d | ∀ t, ‖toEuclidean d (z.2 t)-g z.1 t‖ ≤ ε}
  rw [Set.ofPred_forall]
  refine (isClosed_iInter fun t => isClosed_le ?_ continuous_const).measurableSet
  exact (((toEuclidean d).continuous.comp ((continuous_eval_const t).comp
    continuous_snd)).sub ((hg t).comp continuous_fst)).norm

theorem course_meas (a : ↥unitInterval → Ambient d) (ε : ℝ) : MeasurableSet (course a ε) := by
  unfold course
  rw [Set.ofPred_forall]
  refine (isClosed_iInter fun t => isClosed_le ?_ continuous_const).measurableSet
  exact (((toEuclidean d).continuous.comp (continuous_eval_const t)).sub continuous_const).norm

theorem euclidean_support (d : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ a : ↥unitInterval → Ambient d, a 0 = 0 →
      (∀ t u, ‖a t-a u‖ ≤ L*dist t u) →
      c ≤ (standard d : Measure (Piece d)).real (course a ε) := by
  let e := ε/(‖toEuclidean d‖+1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨c,hc,hm⟩ := support d (show 0 ≤ ‖ground d‖*L by positivity) he
  refine ⟨c,hc,fun a ha hl => ?_⟩
  have hh : Curve (‖ground d‖*L) (fun t => ground d (a t)) := by
    refine ⟨by simp [ha],fun t u => ?_⟩
    rw [← map_sub,mul_assoc]
    exact ((ground d).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hl t u) (norm_nonneg _))
  refine (hm _ hh).trans (measureReal_mono ?_ (measure_ne_top (standard d : Measure (Piece d)) _))
  intro w hw t
  have hi : toEuclidean d (ground d (a t)) = a t :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply _
  change ‖toEuclidean d (w t)-a t‖ ≤ ε
  rw [← hi,← map_sub]
  exact ((toEuclidean d).le_opNorm _).trans
    ((mul_le_mul (le_add_of_nonneg_right zero_le_one) (hw t) (norm_nonneg _)
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity : ‖toEuclidean d‖+1 ≠ 0)))

#print axioms euclidean_support

end
end KiwiLean.P5e.TubeD
