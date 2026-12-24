import KiwiLean.P5d.ProjectedCLT

/-! A covariance-matched Gaussian law without a matrix square root.
Tightness of a single endpoint uses only the second moment. Every
subsequential weak limit has the right projected laws by the scalar CLT. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
noncomputable section

theorem limit_of_compact_tails {E : Type} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (ν : ℕ → ProbabilityMeasure E)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n, (ν n : Measure E) Kᶜ ≤ ε) :
    ∃ B : ProbabilityMeasure E, ∃ f : ℕ → ℕ, StrictMono f ∧ Tendsto (ν ∘ f) atTop (𝓝 B) := by
  have hc : IsCompact (closure (Set.range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    obtain ⟨K,hK,hh⟩ := ht ε hε
    refine ⟨K,hK,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    exact hh n
  obtain ⟨B,_,f,hf,hs⟩ := hc.isSeqCompact (fun n ↦ subset_closure (Set.mem_range_self (f := ν) n))
  exact ⟨B,f,hf,hs⟩

theorem measure_le_nnreal_of_real_le {E : Type} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {S : Set E} {r : ℝ≥0}
    (h : μ.real S ≤ r) : μ S ≤ (r : ℝ≥0∞) := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ S) ENNReal.coe_ne_top).mp
  exact h

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {X : Ω → ℕ → VectorD d} {P : ProbabilityMeasure Ω}

private def terminal (X : Ω → ℕ → VectorD d) (n : ℕ) (ω : Ω) :=
  (Real.sqrt n)⁻¹ • walk (X ω) n

private theorem terminal_measurable (hm : Measurable X) (n : ℕ) :
    Measurable (terminal X n) :=
  (Finset.measurable_fun_sum _ (fun k _ ↦
    (measurable_pi_apply k).comp hm)).const_smul (Real.sqrt n)⁻¹

private theorem terminal_tight (h : WalkIID X (P : Measure Ω)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set (VectorD d), IsCompact K ∧
      ∀ n : ℕ, (P.map (terminal X (n+1)) : Measure (VectorD d)) Kᶜ ≤ ε := by
  obtain ⟨e,he,he'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have he₀ : 0 < (e:ℝ) := ENNReal.coe_pos.mp he
  let V := traceVariance X (P : Measure Ω)
  have hV : 0 ≤ V := traceVariance_nonneg _ _
  let R := Real.sqrt (V/(e:ℝ)+1)
  have hr : 0 < R := by unfold R; positivity
  have hR : V ≤ (e:ℝ)*R^2 := by
    unfold R
    rw [Real.sq_sqrt (by positivity),mul_add,mul_div_cancel₀ _ he₀.ne']
    linarith
  refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,fun n ↦ ?_⟩
  apply le_trans _ he'.le
  apply measure_le_nnreal_of_real_le
  rw [measureReal_def,P.map_apply' (terminal_measurable h.measurable _).aemeasurable
    (Metric.isClosed_closedBall.measurableSet.compl)]
  let N := n+1
  have hp : 0 < (N:ℝ) := by unfold N; positivity
  have hs : terminal X N ⁻¹' (Metric.closedBall 0 R)ᶜ ⊆
      {ω | Real.sqrt N * R < walkDistance X 0 N ω} := by
    intro ω hω
    have hh : R < ‖terminal X N ω‖ := by
      simpa only [Set.mem_preimage,Set.mem_compl_iff,Metric.mem_closedBall,dist_zero_right,
        not_le] using hω
    rw [terminal,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity :
      0 < (Real.sqrt N)⁻¹)] at hh
    have hw : walk (X ω) 0 = 0 := by simp [walk]
    change Real.sqrt N * R < dist (walk (X ω) N) (walk (X ω) 0)
    rw [hw,dist_zero_right]
    exact (lt_inv_mul_iff₀ (by positivity : 0 < Real.sqrt N)).mp hh
  refine (measureReal_mono hs (measure_ne_top _ _)).trans
    ((h.residual_tail (Nat.zero_le N) (by positivity : 0 < Real.sqrt N * R)).trans ?_)
  rw [Nat.sub_zero,mul_pow,Real.sq_sqrt hp.le]
  apply (div_le_iff₀ (by positivity : 0 < (N:ℝ) * R^2)).mpr
  rw [mul_left_comm (e:ℝ)]
  exact mul_le_mul_of_nonneg_left hR hp.le

theorem WalkIID.exists_matching (h : WalkIID X (P : Measure Ω)) :
    ∃ G : ProbabilityMeasure (VectorD d), MatchingGaussian X (P : Measure Ω) id
      (G : Measure (VectorD d)) := by
  let U (n : ℕ) := terminal X (n+1)
  obtain ⟨G,f,hf,hs⟩ := limit_of_compact_tails (fun n ↦ P.map (U n)) (terminal_tight h)
  let N (n : ℕ) := f n+1
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (f n)) hf.tendsto_atTop
  have hc : TendstoInDistribution (fun n ↦ terminal X (N n)) atTop id
      (fun _ ↦ (P : Measure Ω)) (G : Measure (VectorD d)) := by
    refine ⟨fun n ↦ (terminal_measurable h.measurable _).aemeasurable,aemeasurable_id,?_⟩
    change Tendsto _ _ (𝓝 (G.map id))
    rw [show G.map id = G from Subtype.ext Measure.map_id]
    exact hs
  refine ⟨G,fun L ↦ ?_⟩
  let Z (k : ℕ) (ω : Ω) := L (X ω k)
  have hi : iIndepFun Z (P : Measure Ω) :=
    h.independent.comp (fun _ ↦ L) (fun _ ↦ L.continuous.measurable)
  have he (k : ℕ) : IdentDistrib (Z k) (Z 0) (P : Measure Ω) (P : Measure Ω) :=
    (h.identical k).symm.comp L.continuous.measurable
  have hm : MemLp (Z 0) 2 (P : Measure Ω) := h.vector_memLp.continuousLinearMap_comp L
  have hz : (∫ ω, Z 0 ω ∂(P : Measure Ω)) = 0 :=
    (L.integral_comp_comm (h.vector_memLp.integrable (by norm_num))).trans
      ((congrArg L h.vector_center).trans (map_zero L))
  let γ := gaussianReal 0 (variance (Z 0) (P : Measure Ω)).toNNReal
  have hg : HasLaw id γ γ := HasLaw.id
  have hall := tendstoInDistribution_inv_sqrt_mul_sum_sub hg hm hi he
  have hsub : TendstoInDistribution (fun n ↦ L ∘ terminal X (N n)) atTop id
      (fun _ ↦ (P : Measure Ω)) γ := by
    refine ⟨fun n ↦ (L.continuous.measurable.comp
      (terminal_measurable h.measurable _)).aemeasurable,aemeasurable_id,?_⟩
    refine (hall.tendsto.comp hN).congr' (Eventually.of_forall (fun n ↦ ?_))
    apply Subtype.ext
    apply Measure.map_congr
    refine Eventually.of_forall (fun ω ↦ ?_)
    simp only [Function.comp_apply,hz,mul_zero,sub_zero,terminal,walk,map_smul,
      smul_eq_mul,map_sum,Z]
  have hmap := tendstoInDistribution_unique _ (hc.continuous_comp L.continuous) hsub
  rw [Measure.map_id] at hmap
  exact ⟨L.continuous.measurable.aemeasurable,hmap⟩

#print axioms limit_of_compact_tails
#print axioms WalkIID.exists_matching
end
end KiwiLean.P5d
