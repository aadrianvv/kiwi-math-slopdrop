import KiwiLean.P5d.Ottaviani

/-! No strong approximation and no moments of order greater than two.
A coordinatewise Chebyshev bound suffices for the one residual interval
selected by the first crossing, irrespective of covariance rank. -/
namespace KiwiLean.P5d
open Finset MeasureTheory ProbabilityTheory
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d i j : ℕ} {a : ℝ}
    {X : Ω → ℕ → VectorD d} {μ : Measure Ω}

structure WalkIID (X : Ω → ℕ → VectorD d) (μ : Measure Ω) : Prop where
  measurable : Measurable X
  independent : iIndepFun (fun k ω ↦ X ω k) μ
  identical : ∀ i, IdentDistrib (fun ω ↦ X ω 0) (fun ω ↦ X ω i) μ μ
  centered : ∀ c, (∫ ω, X ω 0 c ∂μ) = 0
  finite : ∀ c, MemLp (fun ω ↦ X ω 0 c) 2 μ

def traceVariance (X : Ω → ℕ → VectorD d) (μ : Measure Ω) :=
  ∑ c : Fin d, variance (fun ω ↦ X ω 0 c) μ

theorem traceVariance_nonneg (X : Ω → ℕ → VectorD d) (μ : Measure Ω) :
    0 ≤ traceVariance X μ := sum_nonneg (fun _ _ ↦ variance_nonneg _ _)

variable [IsProbabilityMeasure μ]

theorem WalkIID.coordinate_tail (h : WalkIID X μ) (s : Finset ℕ) (c : Fin d)
    (ha : 0 < a) :
    μ.real {ω | a ≤ |∑ k ∈ s, X ω k c|} ≤
      s.card * variance (fun ω ↦ X ω 0 c) μ / a^2 := by
  let Y (k : ℕ) (ω : Ω) := X ω k c
  have he (k : ℕ) : IdentDistrib (Y 0) (Y k) μ μ :=
    (h.identical k).comp (measurable_pi_apply c)
  have hl (k : ℕ) (_ : k ∈ s) : MemLp (Y k) 2 μ := (he k).memLp_snd (h.finite c)
  have hc : (∫ ω, (∑ k ∈ s, Y k) ω ∂μ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum s (fun k hk ↦ (hl k hk).integrable (by norm_num))]
    exact Finset.sum_eq_zero (fun k _ ↦ (he k).integral_eq.symm.trans (h.centered c))
  have hi : Set.Pairwise (↑s : Set ℕ) (fun k l ↦ IndepFun (Y k) (Y l) μ) :=
    fun _ _ _ _ hkl ↦ (h.independent.indepFun hkl).comp
      (measurable_pi_apply c) (measurable_pi_apply c)
  have hv : variance (∑ k ∈ s, Y k) μ = s.card * variance (Y 0) μ := by
    rw [IndepFun.variance_sum hl hi]
    calc
      _ = ∑ _k ∈ s, variance (Y 0) μ := sum_congr rfl (fun k _ ↦ (he k).variance_eq.symm)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hb := meas_ge_le_variance_div_sq (memLp_finsetSum' s hl) ha
  rw [hc,hv] at hb
  have hnon : 0 ≤ (s.card:ℝ) * variance (Y 0) μ / a^2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (variance_nonneg _ _)) (sq_nonneg _)
  have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hb
  rw [ENNReal.toReal_ofReal hnon] at ht
  simpa only [measureReal_def,sub_zero,Finset.sum_apply,Y] using ht

theorem WalkIID.residual_tail (h : WalkIID X μ) (hij : i ≤ j) (ha : 0 < a) :
    μ.real {ω | a < walkDistance X i j ω} ≤
      ((j-i:ℕ):ℝ) * traceVariance X μ / a^2 := by
  let E (c : Fin d) := {ω | a ≤ |∑ k ∈ Ico i j, X ω k c|}
  have hs : {ω | a < walkDistance X i j ω} ⊆ ⋃ c : Fin d, E c := by
    intro ω hω
    have hg : a < walkDistance X i j ω := hω
    rw [walkDistance_eq X hij ω] at hg
    by_contra he
    apply hg.not_ge
    apply (pi_norm_le_iff_of_nonneg ha.le).mpr
    intro c
    rw [Real.norm_eq_abs,Finset.sum_apply]
    exact (lt_of_not_ge (fun h' ↦ he (Set.mem_iUnion.mpr ⟨c,h'⟩))).le
  calc
    _ ≤ μ.real (⋃ c : Fin d, E c) := measureReal_mono hs (measure_ne_top _ _)
    _ ≤ ∑ c, μ.real (E c) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ c : Fin d, (Ico i j).card * variance (fun ω ↦ X ω 0 c) μ / a^2 :=
      sum_le_sum (fun c _ ↦ h.coordinate_tail _ c ha)
    _ = _ := by rw [← sum_div,← mul_sum,Nat.card_Ico,traceVariance]

theorem WalkIID.residual_half (h : WalkIID X μ) (hij : i ≤ j) (ha : 0 < a)
    (hsmall : 2 * ((j-i:ℕ):ℝ) * traceVariance X μ ≤ a^2) :
    1/2 ≤ μ.real {ω | walkDistance X i j ω ≤ a} := by
  have hb : μ.real {ω | a < walkDistance X i j ω} ≤ 1/2 :=
    (h.residual_tail hij ha).trans ((div_le_iff₀ (by positivity : 0 < a^2)).mpr
      (by linarith only [hsmall]))
  have hm := walkDistance_measurable (X := X) hij
    (fun k _ ↦ (measurable_pi_apply k).comp h.measurable)
  have he : {ω | walkDistance X i j ω ≤ a} = {ω | a < walkDistance X i j ω}ᶜ := by
    ext ω
    simp
  rw [he,probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm)]
  linarith only [hb]

#print axioms WalkIID.coordinate_tail
#print axioms WalkIID.residual_half
end
end KiwiLean.P5d
