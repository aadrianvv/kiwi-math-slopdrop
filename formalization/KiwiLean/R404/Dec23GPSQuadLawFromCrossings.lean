import KiwiLean.R404.Dec23GPSFiniteQuadGuards
import KiwiLean.R404.Dec23GPSPositivePatterns
import KiwiLean.R404.Dec23GPSPhysicalQuadEncoding
import KiwiLean.R404.Dec23GPSCofinalCutoffs
import Mathlib.Topology.Metrizable.Uniformity

/-! A direct input stated *only* in literal lattice events, for one
countable dense family of actual charted quadrilaterals. No continuum
state law, network, boundary regularity, coupling, or metric estimate is
given as a hypothesis. The common weak state law is constructed. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane

instance stateMetric : MetricSpace State := TopologicalSpace.metrizableSpaceMetric State
instance stateNonempty : Nonempty State := ⟨GPSQuad.coloredState (X:=Plane) isClosed_empty⟩
def testFamily : Set (GPSQuad.Quad Plane) := (exists_countable_dense (GPSQuad.Quad Plane)).choose
theorem testFamily_countable : testFamily.Countable := (exists_countable_dense _).choose_spec.1
theorem testFamily_dense : Dense testFamily := (exists_countable_dense _).choose_spec.2

variable {d : Set (GPSQuad.Quad Plane)}

def read (q : d) (k : State) : Bool := @decide (q.val ∈ k.crossed) (Classical.propDecidable _)
theorem measurable_read (q : d) : Measurable (read q) := by
  apply measurable_to_bool
  have E : read q ⁻¹' {true} = {k | q.val ∈ k.crossed} := by ext k; simp [read]
  rw [E]
  exact (GPSQuad.fixed_crossing_closed q.val).measurableSet

theorem finite_controls (hd : Dense d) (ε : ℝ) (hε : 0 < ε) : ∃ S : Finset d, ∀ x y : State,
    GPSCutoff.readCode read S x = GPSCutoff.readCode read S y → dist x y < ε := by
  classical
  have O : IsOpen {v : State × State | dist v.1 v.2 < ε} := isOpen_lt continuous_dist continuous_const
  obtain ⟨S,sub,ctrl⟩ := GPSHereditary.finite_reads_control hd O
    (by intro a; change dist a a < ε; simpa using hε)
  let T := S.preimage ((↑) : d → GPSQuad.Quad Plane) Subtype.val_injective.injOn
  refine ⟨T,fun a b eq => ctrl a b (fun q hq => ?_)⟩
  let z : d := ⟨q,sub q hq⟩
  have hz : z ∈ T := Finset.mem_preimage.mpr hq
  have H := congrFun eq (⟨z,hz⟩ : T)
  change decide (q ∈ a.crossed) = decide (q ∈ b.crossed) at H
  simpa only [decide_eq_true_eq] using (show decide (q ∈ a.crossed) = true ↔ decide (q ∈ b.crossed) = true by rw [H])

def meshStateLaw (x : GPSMarks.Mesh) : ProbabilityMeasure State :=
  ProbabilityMeasure.map (⟨siteLaw x.2,inferInstance⟩ : ProbabilityMeasure Config) (encode x.1.val x.1.property)
def crossesAll (S : Finset d) (x : GPSMarks.Mesh) : Set Config :=
  {w | ∀ q ∈ S, GPSQuad.crossed (⋃ z ∈ openSites w, tile x.1.val z) q.val}

def positiveQuadInput (d : Set (GPSQuad.Quad Plane)) (rate : ℝ → ℝ) : Prop :=
  ∀ (τ : ℝ) (S : Finset d), ∃ c : ℝ, Tendsto
    (fun x : GPSMarks.Mesh => (siteLaw x.2).real (crossesAll S x)) (GPSMarks.approaching rate τ) (𝓝 c)

theorem state_law_from_positive_crossings {rate : ℝ → ℝ} (pos : ∀ᶠ R in atTop, 0 < rate R)
    (hd : Dense d) (raw : positiveQuadInput d rate) :
    ∃ law : ℝ → ProbabilityMeasure State, ∀ τ, Tendsto meshStateLaw (GPSMarks.approaching rate τ) (𝓝 (law τ)) := by
  have H (τ : ℝ) : ∃ v, Tendsto meshStateLaw (GPSMarks.approaching rate τ) (𝓝 v) := by
    have := GPSMarks.approaching_neBot pos τ
    apply GPSCutoff.weak_law_of_finite_patterns _ _ (read (d:=d)) measurable_read (finite_controls hd)
    apply GPSCutoff.positive_to_patterns _ _ _ measurable_read
    intro S
    obtain ⟨t,lim⟩ := raw τ S
    refine ⟨t,lim.congr (fun x => ?_)⟩
    have M : MeasurableSet {k | ∀ q ∈ S, read q k = true} := by
      have F : {k | ∀ q ∈ S, read q k = true} = ⋂ q : S, (read q.val) ⁻¹' ({true} : Set Bool) := by
        ext k; simp
      rw [F]
      exact MeasurableSet.iInter (fun q => (measurable_read q.val) (measurableSet_singleton true))
    change ((siteLaw x.2) (crossesAll S x)).toReal =
      (((siteLaw x.2).map (encode x.1.val x.1.property)) {k | ∀ q ∈ S,read q k=true}).toReal
    rw [Measure.map_apply (continuous_encode x.1.val x.1.property).measurable M]
    congr 2
    ext w
    simp only [crossesAll,mem_ofPred,mem_preimage,read,decide_eq_true_eq]
    exact forall₂_congr (fun q _ => (encode_exact x.1.val x.1.property w q.val).symm)
  exact Classical.axiomOfChoice H

#print axioms finite_controls
#print axioms state_law_from_positive_crossings
end KiwiLean.R404.Triangular.GPSPlane
