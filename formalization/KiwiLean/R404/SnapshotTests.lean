import KiwiLean.R404.SnapshotPadding

/-! # A criterion on countably many lattice probabilities at a fixed tilt

No prescribed limiting values are needed. The test only compares
positive intersections on strictly nested global chart quads, for
one choice of bias on each integer lattice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Snapshot
open Set Filter MeasureTheory GPSQuad DiskThreshold
open scoped ENNReal Topology

theorem weak_of_tests (μ : ℕ → Law)
    (bounds : ∀ S : Finset Index,
      compared (fun t n => (μ n : Measure State) (allTests S t))) :
    ∃ v, Tendsto μ atTop (𝓝 v) := by
  classical
  have : Countable (↥testFamily) := testFamily_countable.to_subtype
  obtain ⟨t,_,conv⟩ := one_padding _ bounds (fun S _ hs _ ht le n =>
    measure_mono (monotone_tests S hs ht le))
  apply GPSCutoff.weak_law_of_finite_patterns _ _ (read (d:=range (pad t))) measurable_read
    (finite_controls (dense_pad t))
  apply GPSCutoff.positive_to_patterns _ _ _ measurable_read
  intro A
  let pick : range (pad t) → Index := fun q => q.property.choose
  have eq (q : range (pad t)) : pad t (pick q) = q.val := q.property.choose_spec
  have code : {x : State | ∀ q ∈ A, read q x = true} = allTests (A.image pick) t := by
    ext x
    simp only [allTests,read,mem_ofPred,decide_eq_true_eq,Finset.forall_mem_image,eq]
  rw [code]
  obtain ⟨p,hp⟩ := conv (A.image pick)
  have bd : p ≤ 1 := le_of_tendsto hp (Eventually.of_forall fun _ => prob_le_one)
  exact ⟨p.toReal,(ENNReal.tendsto_toReal (ne_of_lt (bd.trans_lt ENNReal.one_lt_top))).comp hp⟩

theorem tests_of_weak {μ : ℕ → Law} {v : Law} (weak : Tendsto μ atTop (𝓝 v))
    (S : Finset Index) : compared (fun t n => (μ n : Measure State) (allTests S t)) := by
  intro t u tp tu u1
  have sub := interior_tests S (by exact_mod_cast tp : (0:ℝ) < t)
    (by exact_mod_cast tu : (t:ℝ) < u) (by exact_mod_cast u1)
  exact (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak (closed S t)).trans
    ((measure_mono sub).trans
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak isOpen_interior).trans
        (liminf_le_liminf (Eventually.of_forall fun _ => measure_mono interior_subset))))

def simultaneous (S : Finset Index) (t : ℝ) (n : ℕ) : Set Config :=
  {ω | ∀ i ∈ S, crossed (⋃ z ∈ openSites ω, tile (meshRadius n) z) (pad t i)}

def probability (s : ℝ) (S : Finset Index) (t : ℝ) (n : ℕ) : ℝ≥0∞ :=
  siteLaw (nearCriticalProbability s (meshRadius n)) (simultaneous S t n)

theorem probability_eq (s : ℝ) (S : Finset Index) (t : ℝ) (n : ℕ) :
    probability s S t n = (nearState s n : Measure State) (allTests S t) := by
  change _ = (siteLaw (nearCriticalProbability s (meshRadius n))).map
    (encode (meshRadius n) (mesh_pos n)) (allTests S t)
  rw [Measure.map_apply (continuous_encode _ _).measurable (closed S t).measurableSet]
  unfold probability
  congr 1

theorem snapshot_iff (s : ℝ) :
    (∃ v, Tendsto (nearState s) atTop (𝓝 v)) ↔ ∀ S, compared (probability s S) := by
  have eq (S) : probability s S = fun t n =>
      (nearState s n : Measure State) (allTests S t) :=
    funext fun _ => funext fun _ => probability_eq _ _ _ _
  simp_rw [eq]
  exact ⟨fun ⟨_,h⟩ => tests_of_weak h,weak_of_tests _⟩

#print axioms snapshot_iff
end KiwiLean.R404.Triangular.GPSPlane.Snapshot
