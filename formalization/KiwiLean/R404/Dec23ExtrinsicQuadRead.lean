import KiwiLean.R404.Dec23ClosedTestIntersections
import KiwiLean.R404.Dec23GPSQuadLawFromCrossings
/-! Transferring an ordinary external single-snapshot quad-state theorem
into the native physical encoding without postulating equality of the
two state space topologies. Only its closed single-quad crossing tests,
the published one-quad probabilities, and exact microscopic meanings
are used. No joint tests or continuum law on the native space supplied. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter MeasureTheory Metric GPSMarks
open scoped ENNReal Topology
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
theorem nativePositiveRadius (n:ℕ):0<((n+1:ℕ):ℝ):=by exact_mod_cast Nat.zero_lt_succ n
def snapshotOn (law:ℕ→Bias) (lattice:ℕ→Config→X) (n:ℕ):ProbabilityMeasure X:=
  ProbabilityMeasure.map (⟨siteLaw (law n),inferInstance⟩:ProbabilityMeasure Config) (lattice n)
theorem weak_state_from_single_closed_observations (q:ℕ→Bias) (lattice:ℕ→Config→X) (obs:∀n,Measurable (lattice n))
    (lim:ProbabilityMeasure X) (ordinary:Tendsto (snapshotOn q lattice) atTop (𝓝 lim))
    (E:testFamily→Set X) (closed:∀i,IsClosed (E i))
    (microscopic:∀n (i:testFamily) w,lattice n w∈E i↔i.val∈(encode (n+1:ℕ) (nativePositiveRadius n) w).crossed)
    (individual:∀i,ClosedObservation.Good (snapshotOn q lattice) lim (E i)):
    ∃v:ProbabilityMeasure State,Tendsto (fun n:ℕ=>meshStateLaw (⟨(n+1:ℕ),nativePositiveRadius n⟩,q n)) atTop (𝓝 v):=by
  let : SecondCountableTopology State:=(GPSQuad.quad_state_compact_metric (X:=Plane)).2.2
  have :Countable testFamily:=testFamily_countable.to_subtype
  apply GPSCutoff.weak_law_of_finite_patterns _ _ (read (d:=testFamily)) measurable_read (finite_controls testFamily_dense)
  apply GPSCutoff.positive_to_patterns _ _ _ measurable_read
  intro S
  let A:Set X:={x|∀i∈S,x∈E i}
  let B:Set State:={x|∀i∈S,read i x=true}
  have gm:MeasurableSet A:=by
    have e:A=⋂i∈S,E i:=by ext x;simp [A]
    rw [e];exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun _=>(closed i).measurableSet))
  have gn:MeasurableSet B:=by
    have e:B=⋂i∈S,(read i) ⁻¹' ({true}:Set Bool):=by ext x;simp [B]
    rw [e];exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun _=>(measurable_read i) (measurableSet_singleton true)))
  refine ⟨(lim:Measure X).real A,(ClosedObservation.finite_good ordinary E closed individual S).congr ?_⟩
  intro n
  change (((siteLaw (q n)).map (lattice n)) A).toReal=(((siteLaw (q n)).map (encode (n+1:ℕ) (nativePositiveRadius n))) B).toReal
  rw [Measure.map_apply (obs n) gm,Measure.map_apply (continuous_encode _ _).measurable gn]
  congr 2
  ext w
  change (∀i∈S,lattice n w∈E i)↔∀i∈S,read i (encode (n+1:ℕ) (nativePositiveRadius n) w)=true
  simp only [read,decide_eq_true_eq]
  exact forall₂_congr (fun i _=>microscopic n i w)
#print axioms weak_state_from_single_closed_observations
end KiwiLean.R404.Triangular.GPSPlane