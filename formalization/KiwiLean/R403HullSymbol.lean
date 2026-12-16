import KiwiLean.R403PhysicalSymbol

/-!
# R403: physical gap and kernel identities on the whole compact hull

Angular translation multiplies the transform of a test function by a
character, leaving its energy unchanged. Dominated convergence for the
double kernel pairing and for the bounded-propagation convolution then
passes all of the symbol laws to every hull point.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal ComplexInnerProductSpace Real ComplexConjugate Classical
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s : Set E} {u : E → ℂ} {q : C(E × E, ℂ)} {γ C R : ℝ}

open Hull Band

lemma translate_quadratic (q : C(E × E, ℂ)) (y : E) (u : E → ℂ) :
    quadratic (translate q y) u = quadratic q (moved u (-y)) := by
  unfold quadratic
  rw [Measure.volume_eq_prod E E]
  conv_rhs => rw [← integral_add_right_eq_self _ (unscale y, unscale y)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [moved, translate, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, unscale,
    smul_neg, add_neg_cancel_right]
  rfl

lemma BandGap.translate (h : BandGap s q γ) (y : E) : BandGap s (Hull.translate q y) γ := by
  intro u hu hl
  have he (ξ : E) : ‖𝓕 (moved u (-y)) ξ‖ = ‖𝓕 u ξ‖ := by
    rw [fourier_moved, norm_mul]
    change _ * ‖wave (-y) ξ‖ = _
    rw [StationaryFormula.norm_wave, mul_one]
  rw [translate_quadratic]
  have hi := h _ (moved_integrable hu (-y))
    (hl.comp_measurePreserving (measurePreserving_add_right volume _))
  simp_rw [he] at hi
  have hh : (∫ v, ‖moved u (-y) v‖ ^ 2) = ∫ v, ‖u v‖ ^ 2 :=
    integral_add_right_eq_self (fun v ↦ ‖u v‖ ^ 2) (unscale (-y))
  rwa [hh] at hi

lemma Symbol.translate (h : Symbol s q γ C R) (y : E) :
    Symbol s (Hull.translate q y) γ C R := by
  refine ⟨fun _ ↦ h.bound _, fun v w hv ↦ h.propagation _ _
    (by rwa [dist_add_right]), fun _ _ ↦ h.symmetry _ _, ?_, h.gap.translate y⟩
  intro v w
  have hc := h.convolution (v + unscale y) (w + unscale y)
  rw [← integral_add_right_eq_self _ (unscale y)] at hc
  exact hc

variable {qs : ℕ → C(E × E, ℂ)}

lemma quadratic_limit (hu : Integrable u) (hb : ∀ n z, ‖qs n z‖ ≤ C)
    (ht : ∀ z, Tendsto (fun n ↦ qs n z) atTop (𝓝 (q z))) :
    Tendsto (fun n ↦ quadratic (qs n) u) atTop (𝓝 (quadratic q u)) := by
  unfold quadratic
  apply RCLike.continuous_re.continuousAt.tendsto.comp
  refine tendsto_integral_of_dominated_convergence (fun z : E × E ↦ ‖u z.1‖ * ‖u z.2‖ * C) ?_
    ((hu.norm.mul_prod hu.norm).mul_const C) ?_ ?_
  · intro n
    exact ((Complex.continuous_conj.comp_aestronglyMeasurable
      hu.aestronglyMeasurable.comp_fst).mul
      (qs n).continuous.aestronglyMeasurable).mul hu.aestronglyMeasurable.comp_snd
  · intro n
    refine Eventually.of_forall fun z ↦ ?_
    simp only [norm_mul, Complex.norm_conj]
    rw [mul_right_comm (‖u z.1‖)]
    exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)
  · exact Eventually.of_forall fun z ↦
      ((tendsto_const_nhds (x := conj (u z.1))).mul (ht z)).mul tendsto_const_nhds

lemma Symbol.limit (hC : 0 ≤ C) (h : ∀ n, Symbol s (qs n) γ C R)
    (ht : ∀ z, Tendsto (fun n ↦ qs n z) atTop (𝓝 (q z))) :
    Symbol s q γ C R := by
  refine ⟨fun z ↦ le_of_tendsto (ht z).norm (Eventually.of_forall fun n ↦ (h n).bound z),
    ?_, ?_, ?_, ?_⟩
  · intro v w hd
    exact tendsto_nhds_unique (ht _) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n ↦ ((h n).propagation v w hd).symm))
  · intro v w
    have hl := Complex.continuous_conj.continuousAt.tendsto.comp (ht (w,v))
    exact tendsto_nhds_unique (ht _) (hl.congr' (Eventually.of_forall fun n ↦
      ((h n).symmetry v w).symm))
  · intro v w
    have hi : Integrable ((Metric.closedBall v R).indicator (fun _ ↦ C ^ 2)) :=
      (integrableOn_const (isCompact_closedBall v R).measure_lt_top.ne).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    have hl : Tendsto (fun n ↦ ∫ u, qs n (v,u) * qs n (u,w)) atTop
        (𝓝 (∫ u, q (v,u) * q (u,w))) := by
      refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
      · intro n
        exact (show Continuous (fun u ↦ qs n (v,u) * qs n (u,w)) by fun_prop).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun u ↦ ?_
        by_cases hu : u ∈ Metric.closedBall v R
        · rw [indicator_of_mem hu, norm_mul, sq]
          exact mul_le_mul ((h n).bound _) ((h n).bound _) (norm_nonneg _) hC
        · have hd : R ≤ dist v u := by
            rw [Metric.mem_closedBall, dist_comm] at hu
            exact (lt_of_not_ge hu).le
          rw [indicator_of_notMem hu, (h n).propagation _ _ hd, zero_mul, norm_zero]
      · exact Eventually.of_forall fun u ↦ (ht (v,u)).mul (ht (u,w))
    exact tendsto_nhds_unique hl ((ht _).congr' (Eventually.of_forall fun n ↦
      ((h n).convolution v w).symm))
  · intro u hu hl
    have hh := quadratic_limit hu (fun n ↦ (h n).bound) ht
    exact le_of_tendsto (tendsto_const_nhds.sub hh).abs
      (Eventually.of_forall fun n ↦ (h n).gap u hu hl)

theorem Symbol.hull (hC : 0 ≤ C) (h : Symbol s q γ C R) (p : space q) :
    Symbol s p.val γ C R := by
  obtain ⟨ys, ht⟩ := Hull.approx q p
  exact Symbol.limit hC (fun n ↦ h.translate (ys n)) ht

#print axioms BandGap.translate
#print axioms Symbol.hull

end KiwiLean.R403.Transfer
