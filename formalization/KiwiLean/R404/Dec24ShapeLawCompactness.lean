import KiwiLean.R404.Dec24ShapeWeakLawSupport
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! K1613, §3. Compactness at both levels, with the literal weak Borel
space of finite spatial measures and compact axial disks. Subsequences
are not needed: compactness and the filter cluster criterion give the
right framework even without a nested metrizability theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel

def shapeCompact (C : ℝ≥0) (k : ℕ) : Set (FiniteMeasure (ℝ×ℝ)) :=
  {μ | μ.mass≤C ∧ μ (closedBall 0 (k:ℝ))ᶜ=0}

theorem isCompact_shapeCompact (C : ℝ≥0) (k : ℕ) : IsCompact (shapeCompact C k) :=
  isCompact_setOfPred_finiteMeasure_le_of_isCompact C (isCompact_closedBall _ _)

theorem shapeCompact_mono (C : ℝ≥0) : Monotone (shapeCompact C) := by
  intro i j hij μ hμ
  refine ⟨hμ.1,?_⟩
  have sub : (closedBall (0:ℝ×ℝ) (j:ℝ))ᶜ⊆(closedBall 0 (i:ℝ))ᶜ :=
    compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast hij))
  exact μ.mono_null sub hμ.2

def shapeOuterCompact (C : ℝ≥0) (u : ℕ→ℝ≥0) : Set (ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) :=
  {ν | ∀ k, ν (shapeCompact C k)ᶜ≤u k}

theorem isCompact_shapeOuterCompact (C : ℝ≥0) {u : ℕ→ℝ≥0} (hu : Tendsto u atTop (𝓝 0)) :
    IsCompact (shapeOuterCompact C u) :=
  isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu (isCompact_shapeCompact C)
    (Or.inr (shapeCompact_mono C))

theorem shapeLaw_clusterPt {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {C : ℝ≥0} {u : ℕ→ℝ≥0} (hu : Tendsto u atTop (𝓝 0))
    (tail : ∀ᶠ n in atTop, ∀ k, P n (shapeCompact C k)ᶜ≤u k) :
    ∃ ν∈shapeOuterCompact C u, ClusterPt ν (Filter.map P atTop) := by
  apply (isCompact_shapeOuterCompact C hu).exists_clusterPt
  rw [le_principal_iff]
  exact tail

theorem shapeLaw_tendsto_of_unique_clusterPt {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {C : ℝ≥0} {u : ℕ→ℝ≥0} (hu : Tendsto u atTop (𝓝 0))
    (tail : ∀ᶠ n in atTop, ∀ k, P n (shapeCompact C k)ᶜ≤u k)
    {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    (unique : ∀ Q∈shapeOuterCompact C u, ClusterPt Q (Filter.map P atTop) → Q=ν) :
    Tendsto P atTop (𝓝 ν) :=
  (isCompact_shapeOuterCompact C hu).le_nhds_of_unique_clusterPt tail unique

theorem shapeLaw_cluster_test_limit {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (hν : ClusterPt ν (Filter.map P atTop))
    (φ : BoundedContinuousFunction (FiniteMeasure (ℝ×ℝ)) ℝ) {a : ℝ}
    (h : Tendsto (fun n => ∫ μ, φ μ ∂(P n:Measure (FiniteMeasure (ℝ×ℝ)))) atTop (𝓝 a)) :
    (∫ μ, φ μ ∂(ν:Measure (FiniteMeasure (ℝ×ℝ))))=a := by
  let F (μ : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))) := ∫ x, φ x ∂(μ:Measure (FiniteMeasure (ℝ×ℝ)))
  have cF : Continuous F := ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ
  let L := 𝓝 ν ⊓ Filter.map P atTop
  let : NeBot L := hν
  have t1 : Tendsto F L (𝓝 (F ν)) := (cF.tendsto ν).mono_left inf_le_left
  have t2' : Tendsto F (Filter.map P atTop) (𝓝 a) := by
    change Filter.map F (Filter.map P atTop)≤𝓝 a
    rw [Filter.map_map]
    exact h
  have t2 : Tendsto F L (𝓝 a) := t2'.mono_left inf_le_right
  exact tendsto_nhds_unique t1 t2

#print axioms shapeLaw_clusterPt
#print axioms shapeLaw_cluster_test_limit
end KiwiLean.R404.Triangular
end
