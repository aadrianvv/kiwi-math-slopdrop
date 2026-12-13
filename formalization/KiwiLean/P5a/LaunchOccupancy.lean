import KiwiLean.P5a.LaunchDrift
import KiwiLean.P5a.LaunchSigns

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {u : ℕ} {d : Bool} {b τ : ℝ}

theorem remain_mono (h : i ≤ j) :
    remain (path R N j ω) ≤ remain (path R N i ω) := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (remain_step _ _ _ _).trans ih

def draws (E : Set Tape) (R b : ℝ) (N u i : ℕ) (d : Bool) :=
  E ∩ {ω | drawing R b u d (path R N i ω)}

theorem draws_meas (h : MeasurableSet E) (R b : ℝ) (N u i : ℕ) (d : Bool) :
    MeasurableSet (draws E R b N u i d) :=
  h.inter ((draw_meas R b u d).preimage (path_meas R N i))

def valueAt (π : Measure Proposal) (E : Set Tape) (R b τ : ℝ) (N u i : ℕ) (d : Bool) :=
  ∫ ω, E.indicator (fun x => fund R b τ u d (path R N i x)) ω ∂source π

theorem value_int (π : Measure Proposal) [IsProbabilityMeasure π] (hr : 0 < R)
    (hb : 0 ≤ b) (τ : ℝ) (N u i : ℕ) (d : Bool) :
    Integrable (fun x => fund R b τ u d (path R N i x)) (source π) :=
  (integrable_const (b^2+τ^2)).mono'
    ((fund_meas R b τ u d).comp (path_meas R N i)).aestronglyMeasurable
    (ae_of_all _ fun x => by
      obtain ⟨hl,hu⟩ := fund_bounds hr hb τ u d (path R N i x)
      rw [Real.norm_of_nonneg hl]
      exact hu)

theorem value_bounds (π : Measure Proposal) [IsProbabilityMeasure π] (hr : 0 < R)
    (hb : 0 ≤ b) (h : MeasurableSet E) (τ : ℝ) (N u i : ℕ) (d : Bool) :
    0 ≤ valueAt π E R b τ N u i d ∧
    valueAt π E R b τ N u i d ≤ (b^2+τ^2)*(source π).real E := by
  simpa only [valueAt,zero_mul] using gated_integral h (value_int π hr hb τ N u i d)
    (fun x _ => fund_bounds hr hb τ u d (path R N i x))

theorem value_drift (hr : 0 < R) (hp : ∀ᵐ p ∂π, live p)
    (hb : 0 ≤ b) (hτ : 0 < τ) (hE : Early i E)
    (hc : ∀ ω ∈ E, remain (path R N i ω) ≤ u+1) (d : Bool) :
    valueAt π E R b τ N u (i+1) d ≤ valueAt π E R b τ N u i d -
      (π.real (wide τ) * (τ^2/2)) * (source π).real (draws E R b N u i d) := by
  let c := π.real (wide τ) * (τ^2/2)
  have hc' : 0 < b^2 + τ^2 := by positivity
  have hf (s : State) : ‖fund R b τ u d s‖ ≤ b^2 + τ^2 := by
    obtain ⟨hl,hu⟩ := fund_bounds hr hb τ u d s
    rw [Real.norm_of_nonneg hl]
    exact hu
  have hD := draws_meas hE.1 R b N u i d
  have hi := (value_int π hr hb τ N u i d).indicator hE.1
  have hd := (integrable_const (μ := source π) c).indicator hD
  unfold valueAt
  rw [event_step_bounded π R N hE (fund_meas R b τ u d) hc' hf]
  refine (integral_mono_of_nonneg ?_ (hi.sub hd) ?_).trans_eq ?_
  · refine ae_of_all _ fun ω => ?_
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      exact integral_nonneg fun _ => integral_nonneg fun _ => (fund_bounds hr hb τ u d _).1
    · simp [hw]
  · refine ae_of_all _ fun ω => ?_
    by_cases hw : ω ∈ E
    · simp only [Pi.sub_apply,draws,indicator,mem_inter_iff,mem_ofPred_eq,hw,true_and,ite_true]
      exact state_drift hr hp hb hτ (path_width R N i ω) (hc ω hw) d
    · simp [hw,draws]
  · simp only [Pi.sub_apply]
    rw [integral_sub hi hd,integral_indicator_const _ hD,smul_eq_mul,mul_comm _ c]

def stripCost (π : Measure Proposal) (τ : ℝ) :=
  (1 + τ^2) / (π.real (wide τ) * (τ^2/2))

omit [IsProbabilityMeasure π] in
theorem stripCost_pos (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) :
    0 < stripCost π τ := by unfold stripCost; positivity

/-- Uniform in the revealed prefix and finite horizon. Only launches in
the current crossing are charged, even if later crossings also start. -/
theorem occupancy (hr : 0 < R) (hp : ∀ᵐ p ∂π, live p)
    (hτ : 0 < τ) (hπ : 0 < π.real (wide τ)) (hE : Early j E)
    (hc : ∀ ω ∈ E, remain (path R N j ω) ≤ u+1)
    (d : Bool) (H : ℕ) (hb : 1 ≤ b) :
    (∑ q ∈ Finset.range H, (source π).real (draws E R b N u (j+q) d)) ≤
      stripCost π τ * (source π).real E * b^2 := by
  have hb' : 0 ≤ b := by linarith
  let c := π.real (wide τ) * (τ^2/2)
  have hc' : 0 < c := by unfold c; positivity
  have ht (h : ℕ) :
      c * (∑ q ∈ Finset.range h, (source π).real (draws E R b N u (j+q) d)) +
        valueAt π E R b τ N u (j+h) d ≤ valueAt π E R b τ N u j d := by
    induction h with
    | zero => simp
    | succ h ih =>
      have he := Nat.le_add_right j h
      have hh := value_drift hr hp hb' hτ (early_later hE he)
        (fun ω hw => (remain_mono he).trans (hc ω hw)) d
      rw [Finset.sum_range_succ,mul_add,← Nat.add_assoc]
      dsimp only [c] at *
      linarith
  apply le_of_mul_le_mul_left _ hc'
  refine (le_add_of_nonneg_right (value_bounds π hr hb' hE.1 τ N u (j+H) d).1).trans
    ((ht H).trans ((value_bounds π hr hb' hE.1 τ N u j d).2.trans ?_))
  calc
    _ ≤ ((1+τ^2)*b^2)*(source π).real E := by
      apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      nlinarith [mul_nonneg (sq_nonneg τ) (show 0 ≤ b^2-1 by nlinarith)]
    _ = _ := by
      change _ = c * ((1+τ^2) / c * _ * _)
      field_simp

end
end KiwiLean.P5a.Crossing.Dual.Launch