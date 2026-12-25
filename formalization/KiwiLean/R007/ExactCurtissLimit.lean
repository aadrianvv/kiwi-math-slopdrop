import KiwiLean.R007.ExactCurtissCore

/-! Continuity of the MGF at a weak subsequential limit assuming only an
eventual second exponential moment bound. The limit's integrability is
derived by monotone convergence, not assumed. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionCurtiss
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

theorem limit_of_clip_integrals {μ:Measure ℝ} [IsFiniteMeasure μ] {t c:ℝ}
    (conv:Tendsto (fun k:ℕ=>∫x,clippedExp t k x ∂μ) atTop (𝓝 c)):
    Integrable (fun x:ℝ=>exp (t*x)) μ ∧ mgf id μ t=c:=by
  let f:=fun k:ℕ=>fun x:ℝ=>ENNReal.ofReal (clippedExp t k x)
  have non (k:ℕ)(x:ℝ):0≤clippedExp t k x:=le_min (exp_pos _).le (Nat.cast_nonneg _)
  have isc : Tendsto (fun k=>∫⁻x,f k x ∂μ) atTop (𝓝 (∫⁻x, ENNReal.ofReal (exp (t*x)) ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun k=>((clippedExp t k).continuous.measurable.ennreal_ofReal.aemeasurable)) ?_ ?_
    · apply ae_of_all;intro x i j le
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr le))
    · apply ae_of_all;intro x
      obtain ⟨N,hN⟩:=exists_nat_ge (exp (t*x))
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      change ENNReal.ofReal _ = ENNReal.ofReal (min _ _)
      rw [min_eq_left (hN.trans (Nat.cast_le.mpr hn))]
  have E(k:ℕ): ENNReal.ofReal (∫x,clippedExp t k x ∂μ) = ∫⁻x,f k x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal ((clippedExp t k).integrable (μ:=μ)) (ae_of_all _ (non k))
  have A: Tendsto (fun k=>∫⁻x,f k x ∂μ) atTop (𝓝 (ENNReal.ofReal c)) :=
    ((ENNReal.continuous_ofReal.tendsto c).comp conv).congr E
  have B:=tendsto_nhds_unique isc A
  have I : Integrable (fun x:ℝ=>exp (t*x)) μ :=
    ⟨(by fun_prop : Measurable (fun x:ℝ=>exp (t*x))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x=>(exp_pos (t*x)).le))).mpr (B.trans_lt ENNReal.ofReal_lt_top)⟩
  have cpos:0≤c:=ge_of_tendsto' conv (fun k=>integral_nonneg (non k))
  refine ⟨I,?_⟩
  change (∫ x, exp (t*x) ∂μ)=c
  rw [← ofReal_integral_eq_lintegral_ofReal I (ae_of_all _ (fun x=>(exp_pos (t*x)).le))] at B
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _=>(exp_pos _).le)) cpos).mp B

theorem weak_MGF_limit {ι:Type*} {l:Filter ι} [l.NeBot]
    {ν:ProbabilityMeasure ℝ}{μ:ι→ProbabilityMeasure ℝ}
    (weak:Tendsto μ l (𝓝 ν)) {t c B:ℝ}
    (lim:Tendsto (fun i=>mgf id (μ i:Measure ℝ) t) l (𝓝 c))
    (moment:∀ᶠ i in l,Integrable (fun x:ℝ=>exp (t*x)) (μ i:Measure ℝ) ∧
      Integrable (fun x:ℝ=>exp ((2*t)*x)) (μ i:Measure ℝ) ∧ mgf id (μ i:Measure ℝ) (2*t)≤B):
    Integrable (fun x:ℝ=>exp (t*x)) (ν:Measure ℝ) ∧ mgf id (ν:Measure ℝ) t=c:=by
  let Q:=fun k:ℕ=>∫x,clippedExp t k x ∂(ν:Measure ℝ)
  have H (k:ℕ)(kp:0<k):0≤c-Q k ∧ c-Q k≤B/k:=by
    have Hk:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (clippedExp t k)
    have D:=lim.sub Hk
    have U:=moment.mono fun i h=>mgf_to_clipped h.1 h.2.1 h.2.2 kp
    exact ⟨ge_of_tendsto D (U.mono fun _ h=>h.1),le_of_tendsto D (U.mono fun _ h=>h.2)⟩
  have diff:Tendsto (fun k=>c-Q k) atTop (𝓝 0):=by
    apply squeeze_zero' ((eventually_gt_atTop 0).mono (fun k hk=>(H k hk).1))
      ((eventually_gt_atTop 0).mono (fun k hk=>(H k hk).2))
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply limit_of_clip_integrals
  simpa only[sub_zero,sub_sub_cancel] using (tendsto_const_nhds (x:=c)).sub diff

#print axioms weak_MGF_limit
end KiwiLean.R007.PartitionCurtiss
