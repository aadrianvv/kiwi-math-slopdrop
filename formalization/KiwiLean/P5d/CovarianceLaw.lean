import KiwiLean.P5d.FiniteGaussian
import KiwiLean.P5d.GaussianExcursion

/-! Continuity of the canonical Wiener law under entrywise convergence
of covariance matrices. No uniform nondegeneracy or square-root
regularity is required, even at a singular limit. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {T : ℕ → Matrix (Fin d) (Fin d) ℝ}

theorem stepLaw_tendsto (hs : S.PosSemidef) (ht : ∀ i, (T i).PosSemidef)
    (h : Tendsto T atTop (𝓝 S)) :
    Tendsto (fun i ↦ stepLaw (T i)) atTop (𝓝 (stepLaw S)) := by
  let G (A : Matrix (Fin d) (Fin d) ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    ⟨multivariateGaussian 0 A,inferInstance⟩
  have hh : Tendsto (fun i ↦ G (T i)) atTop (𝓝 (G S)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro x
    let f (A : Matrix (Fin d) (Fin d) ℝ) :=
      Complex.exp (-(↑(x.ofLp ⬝ᵥ A *ᵥ x.ofLp) : ℂ) / 2)
    have he (A : Matrix (Fin d) (Fin d) ℝ) (ha : A.PosSemidef) :
        charFun (G A) x = f A := by
      change charFun (multivariateGaussian 0 A) x = _
      rw [charFun_multivariateGaussian ha]
      simp only [inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub,neg_div,f]
    have hc : Continuous f := by
      have hd : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
          x.ofLp ⬝ᵥ A *ᵥ x.ofLp) :=
        continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hd).neg.div_const _)
    rw [he S hs]
    exact (hc.continuousAt.tendsto.comp h).congr' (Eventually.of_forall
      fun i ↦ (he _ (ht i)).symm)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hh
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem wiener_grid_tendsto (hs : S.PosSemidef) (ht : ∀ i, (T i).PosSemidef)
    (h : Tendsto T atTop (𝓝 S)) (m : ℕ) :
    Tendsto (fun i ↦ meshLaw m (wiener (T i))) atTop (𝓝 (meshLaw m (wiener S))) := by
  simp_rw [wiener_grid]
  have hw : Tendsto (fun i (_ : Fin (m+1)) ↦ stepLaw (T i)) atTop
      (𝓝 (fun _ : Fin (m+1) ↦ stepLaw S)) :=
    tendsto_pi_nhds.mpr fun _ ↦ stepLaw_tendsto hs ht h
  have hp := (ProbabilityMeasure.continuous_pi (α := fun _ : Fin (m+1) ↦ VectorD d)).continuousAt.tendsto.comp hw
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp
    (meshPrimitive_continuous (m+1))

theorem stream_trace (hs : S.PosSemidef) :
    traceVariance streamSteps (streamLaw S : Measure (GaussianStream d)) = S.trace := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have he := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M c c) (stream_covariance hs)
  change covariance (fun ω ↦ streamSteps ω 0 c) (fun ω ↦ streamSteps ω 0 c)
    (streamLaw S : Measure (GaussianStream d)) = S c c at he
  have hm : Measurable (fun ω : GaussianStream d ↦ streamSteps ω 0 c) :=
    (measurable_pi_apply c).comp ((measurable_pi_apply 0).comp
    (stream_iid S).measurable)
  exact (covariance_self hm.aemeasurable).symm.trans he

theorem wiener_tendsto (hs : S.PosSemidef) (ht : ∀ i, (T i).PosSemidef)
    (h : Tendsto T atTop (𝓝 S)) :
    Tendsto (fun i ↦ wiener (T i)) atTop (𝓝 (wiener S)) := by
  have hm := wiener_grid_tendsto hs ht h
  refine weak_of_mesh (fun M ↦ ⟨M,le_rfl,hm M⟩) ?_
  intro δ hδ ε hε
  let u := δ / 6
  have hu : 0 < u := by unfold u; positivity
  have he : 0 < ε/4 := by positivity
  have ht' : Tendsto (fun i ↦ (T i).trace) atTop (𝓝 S.trace) :=
    continuous_id.matrix_trace.continuousAt.tendsto.comp h
  obtain ⟨R,hR⟩ := exists_nat_gt (2*(S.trace+1)/u^2)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((badMesh_vanishes (wiener S) (half_pos hu)).eventually_lt_const he)
  let k := max M R
  let m := 2^k-1
  have hk : k ≤ m := Nat.le_pred_of_lt Nat.lt_two_pow_self
  have hmk : m+1 = 2^k := Nat.sub_add_cancel (by positivity : 0 < (2:ℕ)^k)
  have he' : (meshLaw m (wiener S) : Measure (Fin (m+2) → VectorD d)).real
      (endpointLarge m u) ≤ ε/4 := by
    rw [meshLaw_real _ _ (endpointLarge_closed _ _).measurableSet]
    exact (measureReal_mono (endpointLarge_subset m hu)).trans (hM m
      ((le_max_left _ _).trans hk)).le
  refine ⟨m,?_⟩
  filter_upwards [ht'.eventually_lt_const (lt_add_one _),
    eventual_closed_bound (hm m) (endpointLarge_closed m u) he] with i hi hi'
  have hc : 2*traceVariance streamSteps (streamLaw (T i) : Measure (GaussianStream d)) ≤
      ((m:ℝ)+1)*u^2 := by
    rw [stream_trace (ht i)]
    have hr : (R:ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right _ _).trans hk)
    have hm' := (div_lt_iff₀ (by positivity : 0 < u^2)).mp hR
    linarith only [hi,hm',sq_nonneg u,mul_le_mul_of_nonneg_right hr (sq_nonneg u)]
  have hw := (stream_iid (T i)).brownian_oscillation (wiener_spec (T i)) hmk hu hc
  rw [show 6*u = δ by unfold u; ring] at hw
  exact hw.trans (by linarith only [hi',he'])

theorem wiener_continuous (d : ℕ) :
    ContinuousOn (wiener (d := d)) {S | S.PosSemidef} := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_seqContinuous]
  intro T S h
  exact wiener_tendsto S.property (fun i ↦ (T i).property)
    (continuous_subtype_val.continuousAt.tendsto.comp h)

#print axioms stepLaw_tendsto
#print axioms wiener_grid_tendsto
#print axioms stream_trace
#print axioms wiener_continuous
end
end KiwiLean.P5d
