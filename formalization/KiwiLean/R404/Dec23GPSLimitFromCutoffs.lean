import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compact-state near-critical cutoff principle: construct the full
one-time limit from the fixed-cutoff limits and mesh-uniform probability
that the cutoff changes the state. Not even a candidate continuum law,
a continuum cutoff coupling, or a full trajectory topology is assumed. -/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
namespace KiwiLean.R404.GPSCutoff

/-- A direct approximation of two laws on a common probability space. -/
def CoupledWithin {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (p q : ProbabilityMeasure X) (δ : ℝ) : Prop :=
  ∃ k : ProbabilityMeasure (X × X),
    MeasurePreserving Prod.fst (k:Measure (X×X)) (p:Measure X) ∧
    MeasurePreserving Prod.snd (k:Measure (X×X)) (q:Measure X) ∧
    (k:Measure (X×X)) {xy | δ < dist xy.1 xy.2} ≤ ENNReal.ofReal δ

theorem CoupledWithin.dist_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {p q : ProbabilityMeasure X} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : CoupledWithin p q δ) :
    levyProkhorovDist (p:Measure X) (q:Measure X) ≤ δ := by
  obtain ⟨k,hp,hq,hbad⟩ := h
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hε hB
  have sub : (Prod.fst ⁻¹' B : Set (X×X)) ⊆
      (Prod.snd ⁻¹' (thickening ε B)) ∪ {xy | δ < dist xy.1 xy.2} := by
    intro xy hx
    by_cases close : dist xy.1 xy.2 ≤ δ
    · exact Or.inl (mem_thickening_iff.mpr ⟨xy.1,hx,(dist_comm _ _).trans_lt (close.trans_lt hε)⟩)
    exact Or.inr (lt_of_not_ge close)
  have he := (measure_mono (μ:=(k:Measure (X×X))) sub).trans (measure_union_le _ _)
  rw [← Measure.map_apply hp.measurable hB,hp.map_eq,
    ← Measure.map_apply hq.measurable isOpen_thickening.measurableSet,hq.map_eq] at he
  exact he.trans (add_le_add_right (hbad.trans (ENNReal.ofReal_le_ofReal hε.le)) _)

/-- The cutoff may depend on the tolerance. The convergence and coupling
are along a *single arbitrary filter*, e.g. joint fine meshes and times
approaching a fixed value. The resulting limit is therefore independent
of both chosen approximating sequences. -/
theorem exists_weak_limit_of_coupled_cutoffs {X ι : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]
    (l : Filter ι) [NeBot l] (p : ι → ProbabilityMeasure X)
    (approx : ∀ δ > (0:ℝ), ∃ (q : ι → ProbabilityMeasure X) (v : ProbabilityMeasure X),
      Tendsto q l (𝓝 v) ∧ ∀ᶠ i in l, CoupledWithin (p i) (q i) δ) :
    ∃ v : ProbabilityMeasure X, Tendsto p l (𝓝 v) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω:=X)
  let : CompactSpace (LevyProkhorov (ProbabilityMeasure X)) := e.surjective.compactSpace e.continuous
  let f := fun i => e (p i)
  have c : Cauchy (l.map f) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hp
    have d : 0 < ε/5 := by positivity
    obtain ⟨q,v,lim,close⟩ := approx (ε/5) d
    have L := e.continuous.continuousAt.tendsto.comp lim
    have near : ∀ᶠ i in l, dist (e (q i)) (e v) < ε/5 := Metric.tendsto_nhds.mp L _ d
    let B := ball (e v) (2*ε/5+ε/100)
    have mem : B ∈ l.map f := by
      change ∀ᶠ i in l, f i ∈ B
      filter_upwards [near,close] with i hi hc
      have h := hc.dist_le d.le
      change dist (e (p i)) (e (q i)) ≤ ε/5 at h
      have tri := dist_triangle (e (p i)) (e (q i)) (e v)
      change dist (e (p i)) (e v) < 2*ε/5+ε/100
      linarith
    refine ⟨B,mem,?_⟩
    intro x hx y hy
    change dist x (e v) < 2*ε/5+ε/100 at hx
    change dist y (e v) < 2*ε/5+ε/100 at hy
    have tr := dist_triangle x (e v) y
    rw [dist_comm (e v) y] at tr
    linarith
  obtain ⟨v,hv⟩ := CompleteSpace.complete c
  exact ⟨e.symm v, e.symm.continuous.continuousAt.tendsto.comp (show Tendsto f l (𝓝 v) from hv)⟩

#print axioms CoupledWithin.dist_le
#print axioms exists_weak_limit_of_coupled_cutoffs
end KiwiLean.R404.GPSCutoff
