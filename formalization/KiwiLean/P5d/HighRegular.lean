import KiwiLean.P5d.HighAmplify

/-! Displacements on children for binary growth. Chebyshev suffices:
the regularity loss is borne by each child, not by the gap event. -/
namespace KiwiLean.P5d.High
open MeasureTheory ProbabilityTheory Real
noncomputable section

variable {d n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}
    [IsProbabilityMeasure μ]

theorem irregular_bound (h : WalkIID X μ) {a : ℝ} (ha : 0 < a)
    (ht : 2*n*traceVariance X μ ≤ a^2) :
    μ.real (X ⁻¹' (excursionOK n (2*a))ᶜ) ≤
      2 * μ.real {ω | a < ‖walk (X ω) n‖} := by
  have hr (i : ℕ) (hi : i ≤ n) : 1/2 ≤ μ.real {ω | walkDistance X i n ω ≤ a} :=
    h.residual_half hi ha
      (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n i)) (by norm_num))
        (traceVariance_nonneg X μ)) ht)
  have he (ω : Ω) (i : ℕ) : walkDistance X 0 i ω = ‖walk (X ω) i‖ := by
    simp [walkDistance,walk]
  have hb := ottaviani_walk h.measurable h.independent
    (n := n) (lo := fun _ ↦ 0) (hi := fun _ ↦ n)
    (fun _ _ ↦ Nat.zero_le _) (fun _ hi ↦ hi) a hr
  have hs : X ⁻¹' (excursionOK n (2*a))ᶜ ⊆
      {ω | ∃ i ≤ n, 2*a < walkDistance X 0 i ω} := by
    intro ω hw
    by_contra hn
    exact hw (fun i hi ↦ le_of_not_gt (fun hl ↦
      hn ⟨i,hi,by rw [he]; exact hl⟩))
  exact (measureReal_mono hs (measure_ne_top μ _)).trans (hb.trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hw ↦ by
      obtain ⟨_,_,hh⟩ := hw
      rw [he] at hh
      exact hh) (measure_ne_top μ _)) (by norm_num)))

theorem regular (h : WalkIID X μ) {a : ℝ} (ha : 0 < a)
    (ht : 8*n*traceVariance X μ ≤ a^2) :
    μ.real (X ⁻¹' (excursionOK n (2*a))ᶜ) ≤ 1/4 := by
  have ht' : 2*n*traceVariance X μ ≤ a^2 := by linarith only [ht,sq_nonneg a]
  have he (ω : Ω) : walkDistance X 0 n ω = ‖walk (X ω) n‖ := by simp [walkDistance,walk]
  have hb := h.residual_tail (Nat.zero_le n) ha
  simp only [he,Nat.sub_zero] at hb
  refine (irregular_bound h ha ht').trans
    ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [ht])

def radius (d n : ℕ) := 2*(4*(d:ℝ)*√n)

theorem regular_identity (h : WalkIID X μ) (ht : traceVariance X μ = d)
    (hd : 1 ≤ d) (hn : 0 < n) :
    μ.real (X ⁻¹' (excursionOK n (radius d n))ᶜ) ≤ 1/4 := by
  apply regular h (by positivity)
  rw [ht,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have he : (d:ℝ) ≤ (d:ℝ)^2 := by
    nlinarith only [show (1:ℝ) ≤ d by exact_mod_cast hd]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) n)]

#print axioms regular_identity
end
end KiwiLean.P5d.High
