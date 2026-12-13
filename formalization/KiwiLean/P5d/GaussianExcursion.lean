import KiwiLean.P5d.DyadicLaw

/-! A Gaussian endpoint bound and the Brownian oscillation bound.
Portmanteau in opposite directions for the two events passes the
walk's deterministic-time maximal inequality to the limiting law. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped NNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d m : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)} {a : ℝ}

theorem gaussian_abs_tail {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} {v : ℝ≥0}
    (h : HasLaw Y (gaussianReal 0 v) μ) (r : ℝ) :
    μ.real {ω | r ≤ |Y ω|} ≤ 2 * exp ((v:ℝ)/2 - r) := by
  have hm (t : ℝ) : Integrable (fun ω ↦ exp (t * Y ω)) μ := by
    rw [← mgf_pos_iff,mgf_gaussianReal h]
    exact exp_pos _
  have hs : {ω | r ≤ |Y ω|} ⊆ {ω | r ≤ Y ω} ∪ {ω | Y ω ≤ -r} := by
    intro ω hw
    by_cases hω : 0 ≤ Y ω
    · exact Or.inl (show r ≤ Y ω by
        simpa only [abs_of_nonneg hω] using (show r ≤ |Y ω| from hw))
    · have hh : r ≤ |Y ω| := hw
      rw [abs_of_neg (lt_of_not_ge hω)] at hh
      exact Or.inr (show Y ω ≤ -r by linarith only [hh])
  have hu := measure_ge_le_exp_mul_mgf r (by norm_num : (0:ℝ) ≤ 1) (hm 1)
  have hl := measure_le_le_exp_mul_mgf (-r) (by norm_num : (-1:ℝ) ≤ 0) (hm (-1))
  refine (measureReal_mono hs (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq ?_))
  rw [mgf_gaussianReal h,mgf_gaussianReal h,← exp_add,← exp_add,two_mul]
  congr 2 <;> ring

theorem BrownianMesh.endpoint_tail (hB : BrownianMesh X (P : Measure Ω) B)
    (m : ℕ) (ha : 0 < a) :
    (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) ≤
      ((m:ℝ)+1) * (d * (2 * exp (traceVariance X (P : Measure Ω) / 2 -
        Real.sqrt (m+1:ℕ) * a / 2))) := by
  let μ := (B : Measure (WalkPath d))
  let r := Real.sqrt (m+1:ℕ) * a / 2
  let E (b : Fin (m+1)) (c : Fin d) :=
    {f : WalkPath d | r ≤ |normalizedIncrement m b f c|}
  have hs : meshSample (d := d) m ⁻¹' endpointLarge m a ⊆ ⋃ b, ⋃ c, E b c := by
    rintro f ⟨b,hb⟩
    refine Set.mem_iUnion.mpr ⟨b,?_⟩
    by_contra he
    have hu : ‖normalizedIncrement m b f‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonneg (by unfold r; positivity)).mpr
      intro c
      rw [Real.norm_eq_abs]
      exact (lt_of_not_ge (fun hh ↦ he (Set.mem_iUnion.mpr ⟨c,hh⟩))).le
    rw [normalizedIncrement,norm_smul,Real.norm_of_nonneg (by positivity),← dist_eq_norm] at hu
    have hh := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (m+1:ℕ))
    exact (half_lt_self (by positivity : 0 < Real.sqrt (m+1:ℕ)*a)).not_ge (hh.trans hu)
  have hE (b : Fin (m+1)) (c : Fin d) :
      μ.real (E b c) ≤ 2 * exp (traceVariance X (P : Measure Ω)/2 - r) := by
    let L : VectorD d →L[ℝ] ℝ := ContinuousLinearMap.proj c
    have hh := gaussian_abs_tail (hB.gaussian m b L) r
    refine hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
    have hv : variance (fun ω ↦ X ω 0 c) (P : Measure Ω) ≤ traceVariance X (P : Measure Ω) :=
      single_le_sum (f := fun i : Fin d ↦ variance (fun ω ↦ X ω 0 i) (P : Measure Ω))
        (fun _ _ ↦ variance_nonneg _ _) (mem_univ c)
    rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
    exact sub_le_sub (div_le_div_of_nonneg_right hv (by norm_num)) le_rfl
  rw [meshLaw_real _ _ (endpointLarge_closed _ _).measurableSet]
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le _).trans ?_)
  have hb (b : Fin (m+1)) : μ.real (⋃ c, E b c) ≤
      d * (2 * exp (traceVariance X (P : Measure Ω) / 2 - r)) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have ht := sum_le_sum (s := (univ : Finset (Fin d))) (fun c _ ↦ hE b c)
    rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have ht := sum_le_sum (s := (univ : Finset (Fin (m+1)))) (fun b _ ↦ hb b)
  rwa [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at ht

theorem WalkIID.brownian_oscillation (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) {k : ℕ} (hm : m+1 = 2^k)
    (ha : 0 < a) (hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1) * a^2) :
    (B : Measure (WalkPath d)).real (badMesh m (6*a)) ≤
      2 * (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) := by
  let A := badMesh (d := d) m (6*a)
  let C := endpointLarge (d := d) m a
  let β := (B : Measure (WalkPath d)).real A
  let γ := (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real C
  have hc : IsClosed C := endpointLarge_closed _ _
  have ho : IsOpen A := badMesh_open _ _
  let T (r : ℕ) := Tendsto (fun j ↦ meshLaw r (dyadicLaw P X j)) atTop
    (nhds (meshLaw r B))
  have ht : T m := by
    rw [show m = 2^k-1 by omega]
    exact h.dyadic_mesh_clt hB k
  unfold T at ht
  by_contra! hbad
  have he : 0 < (β-2*γ)/4 := by
    change 2*γ < β at hbad
    linarith only [hbad]
  obtain ⟨j,hj,h₁,h₂⟩ := ((eventually_ge_atTop k).and
    ((eventual_closed_bound (h.dyadic_invariance hB) ho.isClosed_compl he).and
      (eventual_closed_bound ht hc he))).exists
  have hv := h.mesh_oscillation (L := 2^(j-k)) (by positivity) ha hcut
  have hn : (m+1)*2^(j-k) = 2^j := by rw [hm,← pow_add,Nat.add_sub_of_le hj]
  rw [hn] at hv
  rw [probReal_compl_eq_one_sub ho.measurableSet,
    probReal_compl_eq_one_sub ho.measurableSet] at h₁
  change (dyadicLaw P X j : Measure (WalkPath d)).real A ≤ 2 *
    (meshLaw m (dyadicLaw P X j) : Measure (Fin (m+2) → VectorD d)).real C at hv
  unfold β γ at he h₁ h₂
  linarith only [he,h₁,h₂,hv]

#print axioms BrownianMesh.endpoint_tail
#print axioms WalkIID.brownian_oscillation
end
end KiwiLean.P5d
