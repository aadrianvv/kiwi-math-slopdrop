import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

/-! Common invariant probability for a commuting family on a compact metric
space. Averaging one extra map does not lose any previously fixed maps. -/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace KiwiLean.R403

variable {X J : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

private theorem probability_ext {μ ν : ProbabilityMeasure X}
    (eq : ∀ g : X →ᵇ ℝ, (∫ x, g x ∂(μ : Measure X)) = ∫ x, g x ∂(ν : Measure X)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  exact eq g.toBoundedContinuousFunction

private noncomputable def push (f : C(X,X)) (μ : ProbabilityMeasure X) :
    ProbabilityMeasure X := μ.map f

omit [CompactSpace X] in
private theorem fixed_iff (f : C(X,X)) (μ : ProbabilityMeasure X) :
    push f μ = μ ↔ MeasurePreserving f μ μ := by
  constructor
  · intro h
    exact ⟨f.continuous.measurable, congrArg ProbabilityMeasure.toMeasure h⟩
  · intro h
    exact ProbabilityMeasure.toMeasure_injective h.map_eq

omit [CompactSpace X] in
private theorem mean_test (f : C(X,X)) (μ : ProbabilityMeasure X)
    (g : X →ᵇ ℝ) :
    (∫ x, g x ∂(push f μ : Measure X)) = ∫ x, g (f x) ∂(μ : Measure X) := by
  exact integral_map f.continuous.aemeasurable g.continuous.aestronglyMeasurable

theorem exists_invariant_probability [Nonempty X]
    (τ : J → C(X,X)) (comm : ∀ i j, Function.Commute (τ i) (τ j)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ j, MeasurePreserving (τ j) μ μ := by
  classical
  let F (i : J) : Set (ProbabilityMeasure X) := {μ | push (τ i) μ = μ}
  have closed (i : J) : IsClosed (F i) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (τ i).continuous) continuous_id
  have one_more (s : Finset J) (i : J) (μ : ProbabilityMeasure X)
      (fixed : ∀ j ∈ s, μ ∈ F j) :
      ∃ ν : ProbabilityMeasure X, ν ∈ F i ∧ ∀ j ∈ s, ν ∈ F j := by
    let f := τ i
    let u : ProbabilityMeasure X → ProbabilityMeasure X := push f
    have com (j : J) : Function.Commute (push (τ j)) u := by
      intro m
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (τ j) (Measure.map f (m : Measure X)) =
        Measure.map f (Measure.map (τ j) (m : Measure X))
      rw [Measure.map_map (τ j).continuous.measurable f.continuous.measurable,
        Measure.map_map f.continuous.measurable (τ j).continuous.measurable]
      exact congrArg (fun h => Measure.map h (m : Measure X)) (funext (comm j i))
    have fixIter (j : J) (hj : j ∈ s) (k : ℕ) : u^[k] μ ∈ F j := by
      change push (τ j) (u^[k] μ) = _
      rw [((com j).iterate_right k) μ, show push (τ j) μ = μ from fixed j hj]
    let m (n : ℕ) : Measure X :=
      birkhoffAverage ℝ≥0 u (fun q : ProbabilityMeasure X => (q : Measure X)) (n+1) μ
    have prob (n : ℕ) : IsProbabilityMeasure (m n) := by
      constructor
      simp [m,birkhoffAverage,birkhoffSum,ENNReal.smul_def, ENNReal.inv_mul_cancel]
    let v (n : ℕ) : ProbabilityMeasure X := ⟨m n, prob n⟩
    have avg (g : X →ᵇ ℝ) (n : ℕ) :
        (∫ x, g x ∂(v n : Measure X)) =
          birkhoffAverage ℝ≥0 u
            (fun q : ProbabilityMeasure X => ∫ x, g x ∂(q : Measure X)) (n+1) μ := by
      change (∫ x, g x ∂m n) = _
      have hsum : (∫ x, g x ∂(∑ k ∈ Finset.range (n+1), (u^[k] μ : Measure X))) =
          ∑ k ∈ Finset.range (n+1), ∫ x, g x ∂(u^[k] μ : Measure X) := by
        apply integral_finsetSum_measure
        intro k _
        exact g.integrable (μ := (u^[k] μ : Measure X))
      simp only [m,birkhoffAverage,birkhoffSum,integral_smul_nnreal_measure,hsum]
    have retain (j : J) (hj : j ∈ s) (n : ℕ) : v n ∈ F j := by
      change push (τ j) (v n) = v n
      apply probability_ext
      intro g
      rw [mean_test]
      change (∫ x, (g.compContinuous (τ j)) x ∂(v n : Measure X)) = _
      rw [avg,avg]
      simp only [birkhoffAverage,birkhoffSum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      change (∫ x, g ((τ j) x) ∂(u^[k] μ : Measure X)) = _
      rw [← mean_test, show push (τ j) (u^[k] μ) = _ from fixIter j hj k]
    obtain ⟨ν, _, lim⟩ := isCompact_univ.exists_mapClusterPt (u := v) (f := atTop) (by simp)
    refine ⟨ν, ?_, ?_⟩
    · change push f ν = ν
      apply probability_ext
      intro g
      rw [mean_test]
      apply ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt f.continuous lim
      let g' (q : ProbabilityMeasure X) := ∫ x, g x ∂(q : Measure X)
      have hb : Bornology.IsBounded (Set.range g') := by
        apply Metric.isBounded_range_iff.mpr
        refine ⟨2 * ‖g‖, fun a b => ?_⟩
        have h (q : ProbabilityMeasure X) : ‖g' q‖ ≤ ‖g‖ :=
          by simpa [g',measureReal_def] using
            (norm_integral_le_of_norm_le_const (μ := (q : Measure X)) (ae_of_all _ g.norm_coe_le_norm))
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [h a, h b])
      have dit := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb u μ
      have hh (n : ℕ) :
          (∫ x, (g ∘ f) x ∂(v n : Measure X)) - ∫ x, g x ∂(v n : Measure X) =
            birkhoffAverage ℝ u g' (n+1) (u μ) - birkhoffAverage ℝ u g' (n+1) μ := by
        change (∫ x, (g.compContinuous f) x ∂(v n : Measure X)) - _ = _
        rw [avg,avg]
        simp only [birkhoffAverage_apply_congr_ring (R := ℝ≥0) (S := ℝ)]
        congr 1
        rw [← birkhoffAverage_comp_apply]
        congr 1
        funext q
        exact (mean_test f q g).symm
      simpa only [hh] using (tendsto_add_atTop_iff_nat 1).mpr dit
    · intro j hj
      exact (closed j).mem_of_mapClusterPt lim (Eventually.of_forall (retain j hj))
  let C (s : Finset J) : Set (ProbabilityMeasure X) := ⋂ j ∈ s, F j
  have cl (s : Finset J) : IsClosed (C s) := isClosed_iInter fun j => isClosed_iInter fun _ => closed j
  have ne (s : Finset J) : (C s).Nonempty := by
    induction s using Finset.induction_on with
    | empty =>
      have x := Classical.choice (inferInstance : Nonempty X)
      exact ⟨(Measure.dirac x).toProbabilityMeasure, by simp [C]⟩
    | insert i s _ ih =>
      obtain ⟨μ,hμ⟩ := ih
      obtain ⟨ν,hi,hrest⟩ := one_more s i μ (by simpa [C] using hμ)
      exact ⟨ν, by simpa [C, Finset.mem_insert, or_imp, forall_and] using ⟨hi,hrest⟩⟩
  obtain ⟨μ,hμ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (by
      intro s t
      refine ⟨s ∪ t, ?_, ?_⟩
      · intro q hq
        have h : ∀ j ∈ s ∪ t, q ∈ F j := by simpa only [C, Set.mem_iInter] using hq
        simpa only [C, Set.mem_iInter] using fun j hj => h j (Finset.mem_union.mpr (Or.inl hj))
      · intro q hq
        have h : ∀ j ∈ s ∪ t, q ∈ F j := by simpa only [C, Set.mem_iInter] using hq
        simpa only [C, Set.mem_iInter] using fun j hj => h j (Finset.mem_union.mpr (Or.inr hj))) ne
    (fun s => (cl s).isCompact) cl
  refine ⟨μ, inferInstance, fun j => (fixed_iff (τ j) μ).mp ?_⟩
  have h := Set.mem_iInter.mp hμ ({j} : Finset J)
  simpa [C,F] using h

#print axioms exists_invariant_probability

end KiwiLean.R403
