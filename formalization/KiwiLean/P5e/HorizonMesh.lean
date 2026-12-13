import KiwiLean.P5d.GaussianExcursion

/-! A logarithmic oscillation allowance in unscaled unit intervals
costs no exponent. A Gaussian linear-tail tilt is sufficient. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory ProbabilityTheory KiwiLean.P5d Filter Real
noncomputable section

def rough (N : ℕ) : Set (WalkPath 2) := badMesh (N-1) (24*log N / √N)

theorem rough_meas (N : ℕ) : MeasurableSet (rough N) := (badMesh_open _ _).measurableSet

theorem rough_bound {Ξ : Type} [MeasurableSpace Ξ] {P : ProbabilityMeasure Ξ}
    {X : Ξ → ℕ → VectorD 2} {B : ProbabilityMeasure (WalkPath 2)}
    (hi : WalkIID X (P : Measure Ξ)) (hB : BrownianMesh X (P : Measure Ξ) B) :
    ∀ᶠ N : ℕ in atTop, (∃ m : ℕ, N = 2^m) →
      (B : Measure (WalkPath 2)).real (rough N) ≤ 1/32 := by
  let V := traceVariance X (P : Measure Ξ)
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max 1 V),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (256*exp (V/2)),
    eventually_gt_atTop 0] with N hN hV hn
  rintro ⟨m,hm⟩
  have hn' : 0 < (N:ℝ) := by positivity
  have hl := (le_max_left _ _).trans hN
  have hv := (le_max_right _ _).trans hN
  have hp : 0 < log N := by linarith
  have he : N-1+1 = N := by omega
  have he' : ((N-1:ℕ):ℝ)+1 = N := by exact_mod_cast he
  let a := 4*log N / √N
  have ha : 0 < a := by unfold a; positivity
  have hh : 2*V ≤ (((N-1:ℕ):ℝ)+1) * a^2 := by
    unfold a
    rw [he',div_pow,Real.sq_sqrt hn'.le,mul_div_cancel₀ _ hn'.ne']
    nlinarith
  have h := (hi.brownian_oscillation hB (he.trans hm) ha hh).trans
    (mul_le_mul_of_nonneg_left (hB.endpoint_tail (N-1) ha) (by norm_num))
  rw [he,he',show 6*a = 24*log N / √N by unfold a; ring,
    show √(N:ℝ)*a / 2 = 2 * log N by
      unfold a
      rw [mul_div_cancel₀ _ (by positivity : (√(N:ℝ)) ≠ 0)]
      ring,
    exp_sub,two_mul (log (N:ℝ)),exp_add,exp_log hn',← sq (N:ℝ)] at h
  refine h.trans ?_
  change 2 * ((N:ℝ) * ((2:ℕ) * (2 * (exp (V/2) / ((N:ℝ)^2))))) ≤ 1/32
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [hV]

#print axioms rough_bound
end
end KiwiLean.P5e.Bonus
