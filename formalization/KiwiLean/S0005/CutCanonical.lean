import KiwiLean.S0005.EndReduction

/-! # Brownian motion on the space of continuous paths -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

def readPath (u : ℝ) (f : PathSpace) := f (projIcc 0 1 zero_le_one u)

theorem read_cont : Continuous (Function.uncurry readPath) := by
  change Continuous (fun p : ℝ × PathSpace => p.2 (projIcc 0 1 zero_le_one p.1))
  fun_prop

theorem read_meas (u : ℝ) : Measurable (readPath u) :=
  read_cont.measurable.comp (measurable_const.prodMk measurable_id)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {W : ℝ → Ω → ℂ} {w : Ω → PathSpace}

theorem read_brownian (h : Brownian μ W) (m : Measurable w)
    (ver : ∀ᵐ ω ∂μ, ∀ t : unitInterval, w ω t = W t ω) :
    Brownian (μ.map w) readPath := by
  have v {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : W u =ᵐ[μ] readPath u ∘ w := by
    filter_upwards [ver] with ω hw
    unfold readPath
    simp only [Function.comp_apply,projIcc_of_mem _ hu]
    exact (hw ⟨u,hu⟩).symm
  have step {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
      W t - W s =ᵐ[μ] (readPath t - readPath s) ∘ w :=
    (v ⟨hs.trans hst.le,ht⟩).sub (v ⟨hs,hst.le.trans ht⟩)
  refine ⟨read_cont.measurable,ae_of_all _ (fun f => ?_),?_,?_,?_⟩
  · exact (f.continuous.comp (by fun_prop : Continuous (projIcc (0:ℝ) 1 zero_le_one))).continuousOn
  · rw [ae_map_iff m.aemeasurable (measurableSet_eq_fun (read_meas _) measurable_const)]
    filter_upwards [h.start,v ⟨le_rfl,zero_le_one⟩] with ω z e
    exact e.symm.trans z
  · intro s t hs hst ht
    have hist : history W s =ᵐ[μ] history readPath s ∘ w := by
      filter_upwards [ver] with ω hw
      funext u
      have g : max 0 (min s u) ∈ Icc (0:ℝ) 1 :=
        ⟨le_max_left ..,max_le zero_le_one ((min_le_left ..).trans (hst.le.trans ht))⟩
      simp only [Function.comp_apply,history,readPath,projIcc_of_mem _ g]
      exact (hw ⟨_,g⟩).symm
    have j := (h.indep hs hst ht).congr hist (step hs hst ht)
    have mh : Measurable (history readPath s) := Measurable.of_eval fun _ => read_meas _
    have md := (read_meas t).sub (read_meas s)
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B ma mb
    rw [Measure.map_apply m ((mh ma).inter (md mb)),Measure.map_apply m (mh ma),
      Measure.map_apply m (md mb),preimage_inter]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp j) A B ma mb
  · intro s t hs hst ht
    have md := (read_meas t).sub (read_meas s)
    refine ⟨md.aemeasurable,?_⟩
    rw [Measure.map_map md m,← Measure.map_congr (step hs hst ht)]
    exact (h.increment hs hst ht).map_eq

#print axioms read_brownian
end KiwiLean.S0005.Ends
