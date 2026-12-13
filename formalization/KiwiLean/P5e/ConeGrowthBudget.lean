import KiwiLean.P5e.DirectMesh

/-! The logarithmic mesh margin absorbs any fixed finite trace
variance in fixed dimension. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory ProbabilityTheory KiwiLean.P5d Filter Real
open KiwiLean.P5e.Bonus (meshMargin)
noncomputable section

variable {d : ℕ} {B : ProbabilityMeasure (WalkPath d)}
  {Ξ : Type} [MeasurableSpace Ξ] {P : ProbabilityMeasure Ξ} {X : Ξ → ℕ → VectorD d}

theorem growth_budget (hB : BrownianMesh X (P : Measure Ξ) B) :
    ∀ᶠ N : ℕ in atTop, 2 * traceVariance X (P : Measure Ξ) ≤ (((N-1:ℕ):ℝ)+1)*(meshMargin N)^2 ∧
      (meshLaw (N-1) B : Measure (Fin (N-1+2) → VectorD d)).real
        (endpointLarge (N-1) (meshMargin N)) ≤ 1/256 := by
  let V := traceVariance X (P : Measure Ξ)
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max 1 V),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (512*(d:ℝ)*exp (V/2)),
    eventually_gt_atTop 0] with N hN hV hn
  have hn' : 0 < (N:ℝ) := by positivity
  have hl := (le_max_left _ _).trans hN
  have hv := (le_max_right _ _).trans hN
  have hp : 0 < log N := by linarith
  have he : N-1+1 = N := by omega
  have he' : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast he
  have ha : 0 < meshMargin N := by unfold meshMargin; positivity
  constructor
  · change 2*V ≤ _
    rw [meshMargin,he',div_pow,Real.sq_sqrt hn'.le,mul_div_cancel₀ _ hn'.ne']
    nlinarith
  have h := hB.endpoint_tail (N-1) ha
  rw [he,he',show √(N:ℝ)*meshMargin N / 2 = 2 * log N by
      unfold meshMargin
      rw [mul_div_cancel₀ _ (by positivity : (√(N:ℝ)) ≠ 0)]
      ring,
    exp_sub,two_mul (log (N:ℝ)),exp_add,exp_log hn',← sq (N:ℝ)] at h
  refine h.trans ?_
  change (N:ℝ) * ((d:ℝ) * (2 * (exp (V/2) / ((N:ℝ)^2)))) ≤ 1/256
  field_simp
  linarith only [hV]

#print axioms growth_budget
end
end KiwiLean.P5e.KOrder