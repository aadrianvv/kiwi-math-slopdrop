import Mathlib.MeasureTheory.Measure.Portmanteau
/-! Dense simultaneous continuity observations for an arbitrary (possibly
dependent) external limit.  A nested pencil of closed crossing tests whose
harder member is interior to the easier one has pairwise disjoint boundaries;
a probability law therefore sees only countably many bad parameters. -/
noncomputable section
namespace KiwiLean.R404.ContinuityPencil
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
variable {X I Q : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
abbrev Param := Set.Ioo (0:ℝ) 1

theorem bad_countable (μ : Measure X) [SFinite μ] (A : Param → Set X)
    (nested : ∀ s t : Param, s < t → closure (A s) ⊆ interior (A t)) :
    Set.Countable {t : Param | 0 < μ (frontier (A t))} := by
  apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => isClosed_frontier.measurableSet)
  intro s t ne
  have one (a b : Param) (h : a < b) : Disjoint (frontier (A a)) (frontier (A b)) := by
    exact disjoint_interior_frontier.mono_left (frontier_subset_closure.trans (nested a b h))
  rcases lt_or_gt_of_ne ne with h|h
  · exact one _ _ h
  · exact (one _ _ h).symm

theorem small_common [Countable I] (μ : I → ProbabilityMeasure X) (A : I → Param → Set X)
    (nested : ∀ i (s t : Param), s < t → closure (A i s) ⊆ interior (A i t))
    {b : ℝ} (pos : 0 < b) :
    ∃ t : Param, (t:ℝ) < b ∧ ∀ i, (μ i : Measure X) (frontier (A i t)) = 0 := by
  classical
  let bad : Set Param := ⋃ i, {t | 0 < (μ i : Measure X) (frontier (A i t))}
  have cb : bad.Countable := Set.countable_iUnion (fun i => bad_countable (μ i : Measure X) (A i) (nested i))
  have cz : volume ((Subtype.val : Param → ℝ) '' bad) = 0 := (cb.image _).measure_zero _
  let c := min 1 b
  have cp : 0 < c := lt_min zero_lt_one pos
  have nz : 0 < volume (Ioo (0:ℝ) c) := by simpa only [Real.volume_Ioo,sub_zero,ENNReal.ofReal_pos] using cp
  have nz' : volume (Ioo (0:ℝ) c \ ((Subtype.val : Param → ℝ) '' bad)) ≠ 0 := by
    rwa [measure_sdiff_null cz,←pos_iff_ne_zero]
  obtain ⟨x,hx,avoid⟩ := nonempty_of_measure_ne_zero nz'
  let t : Param := ⟨x,hx.1,hx.2.trans_le (min_le_left _ _)⟩
  refine ⟨t,hx.2.trans_le (min_le_right _ _),?_⟩
  intro i
  apply le_zero_iff.mp
  apply le_of_not_gt
  intro hp
  exact avoid ⟨t,Set.mem_iUnion.mpr ⟨i,hp⟩,rfl⟩

theorem dense_common [TopologicalSpace Q] [Countable I] (μ : I → ProbabilityMeasure X)
    (A : I → Q → Set X) (p : Q → ℝ → Q) (zero : ∀ q, p q 0 = q)
    (cont : ∀ q, ContinuousAt (p q) 0)
    (nested : ∀ i q (s t : Param), s < t → closure (A i (p q s)) ⊆ interior (A i (p q t))) :
    Dense {q : Q | ∀ i, (μ i : Measure X) (frontier (A i q)) = 0} := by
  apply dense_iff_inter_open.mpr
  rintro U o ⟨q,hq⟩
  have N : (p q) ⁻¹' U ∈ 𝓝 (0:ℝ) := (cont q) (o.mem_nhds ((zero q).symm ▸ hq))
  obtain ⟨ε,ep,sub⟩ := Metric.mem_nhds_iff.mp N
  obtain ⟨t,lt,good⟩ := small_common μ (fun i (s:Param) => A i (p q s)) (fun i => nested i q) ep
  refine ⟨p q t,sub ?_,good⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t.2.1] using lt

theorem countable_dense_common [TopologicalSpace Q] [SecondCountableTopology Q] [Countable I]
    (μ : I → ProbabilityMeasure X) (A : I → Q → Set X) (p : Q → ℝ → Q) (zero : ∀ q,p q 0=q)
    (cont : ∀ q,ContinuousAt (p q) 0)
    (nested : ∀ i q (s t : Param), s < t → closure (A i (p q s)) ⊆ interior (A i (p q t))) :
    ∃ d : Set Q, d.Countable ∧ Dense d ∧ ∀ q ∈ d, ∀ i, (μ i : Measure X) (frontier (A i q)) = 0 := by
  obtain ⟨d,h,c,z⟩ := (dense_common μ A p zero cont nested).exists_countable_dense_subset
  exact ⟨d,c,z,fun _ hq => h hq⟩

#print axioms countable_dense_common
end KiwiLean.R404.ContinuityPencil
