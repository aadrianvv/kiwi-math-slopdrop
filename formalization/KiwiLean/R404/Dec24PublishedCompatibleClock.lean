import KiwiLean.R404.Dec24GPSBoundaryIntegerPath
import KiwiLean.R404.Dec24ObservationClock
/-! Read the published input with its *own* compatible metric (including
GPS (9.7)).  The theorem requires no separately supplied metrizability
or J1 convergence for the raw or native state space. A homeomorphism of
presentations suffices, since the state space is compact; one common
Skorokhod clock transports the entire joint observation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter TopologicalSpace MeasureTheory GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
structure PublishedBoundaryPath (h:Z ≃ₜ Bound) (S:SourceSnapshots) (a:ℕ→ℝ) (T:Type*)
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] where
  eval : T → ℝ → Z
  eval_measurable : ∀ t,Measurable (fun x=>eval x t)
  sample : ℕ → Marks → T
  sample_measurable : ∀ n,Measurable (sample n)
  literal : ∀ (n:ℕ) (p:Bias), 0<a (n+1) → ∀ᵐ m ∂markLaw,
    h (eval (sample n m) (linearTime a p (n+1)))=S.encode n (configuration p m)
  limit : ProbabilityMeasure T
  weak : Tendsto (fun n=>originalMarks.map (sample n)) atTop (𝓝 limit)
  no_fixed_jump : ∀ t,∀ᵐ x ∂(limit:Measure T), ContinuousAt (eval x) t
  align : ∀ t y,ContinuousAt (eval y) (t-1) → ContinuousAt (eval y) (t+1) →
    ∀ x:ℕ→T,Tendsto x atTop (𝓝 y) → ∃ clocks:ℕ→CofinalJ1.GPSClockWindow t ≃ CofinalJ1.GPSClockWindow t,
    ∀ ε>0,∀ᶠ n in atTop,∀ s,dist (clocks n s) s<ε ∧ dist (eval (x n) (clocks n s).val) (eval y s.val)<ε

def PublishedBoundaryPath.toPrior [MetrizableSpace Bound] (h:Z≃ₜBound)
    (S:SourceSnapshots) (a:ℕ→ℝ) (P:PublishedBoundaryPath h S a T) : BoundaryIntegerPathPrior S a T := by
  let : MetricSpace Bound := metrizableSpaceMetric Bound
  let : CompactSpace Z := h.symm.compactSpace
  exact {
    eval := fun x t=> h (P.eval x t)
    eval_measurable := fun s=> h.continuous.measurable.comp (P.eval_measurable s)
    sample := P.sample
    sample_measurable := P.sample_measurable
    literal := P.literal
    limit := P.limit
    weak := P.weak
    no_fixed_jump := fun s=> (P.no_fixed_jump s).mono fun _ c=> h.continuous.continuousAt.comp c
    align := by
      intro s y left right x cx
      obtain ⟨clock,good⟩:=P.align s y ((h.comp_continuousAt_iff (P.eval y) _).mp left)
        ((h.comp_continuousAt_iff (P.eval y) _).mp right) x cx
      exact ⟨clock,ObservationClock.transfer h.continuous (fun n (w:CofinalJ1.GPSClockWindow s)=>P.eval (x n) w.val)
        (fun w=> P.eval y w.val) (fun n=> clock n) good⟩ }

theorem real_pair_from_published_metric (h:Z≃ₜBound) (S:SourceSnapshots) {U:ℝ→Set Site} {C d:ℝ}
    (P:PublishedBoundaryPath h S (fun n=>Clock.weight (U n)) T) (ds:Clock.DiskInput U C d) (t:ℝ) :
    ∃ m:ProbabilityMeasure (State×State),∀(R:ℕ→ℝ)(rp:∀i,0<R i), Tendsto R atTop atTop →
      Tendsto (fun i=>pairOfStates (R i) (rp i) critical (nearCriticalProbability t (R i))) atTop (𝓝 m) := by
  let : MetrizableSpace Bound := h.symm.isEmbedding.metrizableSpace
  let : MetricSpace Bound := metrizableSpaceMetric Bound
  exact critical_signed_pair_from_GPS_boundary_integer_path_at_disk_mask (P.toPrior h S _) ds t
#print axioms real_pair_from_published_metric
end KiwiLean.R404.Triangular.DiskThreshold
