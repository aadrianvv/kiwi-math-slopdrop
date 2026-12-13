import KiwiLean.P5e.RestartDSup
import KiwiLean.P5e.RestartDStandard
import KiwiLean.P5e.TubeMass
import KiwiLean.P5d.HighIdentity

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

/-- The product-box lower bound is in the sup norm on the raw coordinates.
We transfer to Euclidean space only after the whole trajectory is controlled. -/
theorem box_mass {x : VectorD d} {L r : ℝ} (hx : ‖x‖ ≤ L)
    (hr : 0 < r) (hu : r ≤ 1) :
    (Tube.floorPDF L*r)^d ≤ (High.standard d).real {y | ‖y-x‖ ≤ r} := by
  let J (i : Fin d) := Set.Icc (x i) (x i+r)
  have hs : Set.pi univ J ⊆ {y | ‖y-x‖ ≤ r} := by
    intro y hy
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => ?_
    have hi : y i ∈ Set.Icc (x i) (x i+r) := hy i (mem_univ i)
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hi.1)]
    exact sub_le_iff_le_add'.mpr hi.2
  refine le_trans ?_ (measureReal_mono hs (measure_ne_top (High.standard d) _))
  rw [Measure.real,High.standard,Measure.pi_pi,ENNReal.toReal_prod]
  have hb (i : Fin d) : Tube.floorPDF L*r ≤ (gaussianReal 0 1).real (J i) := by
    have hl := (norm_le_pi_norm x i).trans hx
    rw [Real.norm_eq_abs] at hl
    simpa only [normal,Real.toNNReal_one] using Tube.interval_mass hl hr hu
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Measure.real] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => (mul_pos (Tube.floor_pos L) hr).le)
      (fun i _ => hb i)

def steer (x : VectorD d) (r K : ℝ) : Set (Piece d) :=
  {w | ‖w 1-x‖ ≤ r ∧ ∀ t, ‖w t‖ ≤ K}

theorem steer_meas (x : VectorD d) (r K : ℝ) : MeasurableSet (steer x r K) := by
  have hc : IsClosed {w : Piece d | ∀ t, ‖w t‖ ≤ K} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_le (continuous_eval_const t).norm continuous_const
  exact ((isClosed_le ((continuous_eval_const 1).sub continuous_const).norm
    continuous_const).inter hc).measurableSet

def capCost (d : ℕ) := 4*(d:ℝ)*exp ((d:ℝ)/2)

theorem steer_bound {x : VectorD d} {L r K : ℝ} (hx : ‖x‖ ≤ L)
    (hr : 0 < r) (hu : r ≤ 1) (hk : 0 < K) (hc : 2*(d:ℝ) ≤ (K/12)^2) :
    (Tube.floorPDF L*r)^d - capCost d*exp (-(1/24)*K) ≤
      (standard d : Measure (Piece d)).real (steer x r K) := by
  let ν := (standard d : Measure (Piece d))
  let S := {y : VectorD d | ‖y-x‖ ≤ r}
  let U := {w : Piece d | K ≤ ‖w‖}
  have hs : MeasurableSet S :=
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hi : (fun w : Piece d => w 1) ⁻¹' S ⊆ steer x r K ∪ U := by
    intro w hw
    refine or_iff_not_imp_right.mpr (fun hh => ⟨hw,fun t => ?_⟩)
    exact (w.norm_coe_le_norm t).trans (lt_of_not_ge hh).le
  have he : ν.map (fun w : Piece d => w 1) = High.standard d :=
    (endpoint_stepLaw (High.identityMatrix d)).trans (High.standard_eq d)
  have hh : (Tube.floorPDF L*r)^d ≤ ν.real ((fun w : Piece d => w 1) ⁻¹' S) := by
    rw [← map_measureReal_apply (continuous_eval_const _).measurable hs,he]
    exact box_mass hx hr hu
  have hv : traceVariance streamSteps
      (streamLaw (High.identityMatrix d) : Measure (GaussianStream d)) = d := High.reference_trace d
  have ht := norm_tail (stream_iid (High.identityMatrix d)) (wiener_spec (High.identityMatrix d))
    hk (by rw [hv]; exact hc)
  rw [hv] at ht
  exact sub_le_iff_le_add.mpr (hh.trans ((measureReal_mono hi (measure_ne_top ν _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ht))))

#print axioms steer_bound

end
end KiwiLean.P5e.TubeD
