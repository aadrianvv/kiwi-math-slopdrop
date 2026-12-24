import KiwiLean.R404.Dec24IntegerStateTransfer
import KiwiLean.R404.Dec24SkorokhodWhole
import KiwiLean.R404.Dec24GPSNoFixedJump
import KiwiLean.R404.Dec24DiskBoundaryCoasts
/-! Raw GPS path source with its own metric presentation. Unlike the
older clock interface there is no alignment field at any translated time
window. The only metric declaration is the lower bound given by the
literal printed distance (9.8). Weak convergence is the *integer*
unmarked trajectory theorem; the paired snapshots below use common
actual Bernoulli labels before taking limits. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open TopologicalSpace Set Filter Topology MeasureTheory GPSPlane GPSMarks GPSQuad KiwiLean.R398.Arm
open scoped ENNReal
variable {Z T:Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
structure Published98 (h:Z≃ₜBound) (a:ℕ→ℝ) (T:Type*) [PseudoMetricSpace T]
    [MeasurableSpace T] [OpensMeasurableSpace T] where
  eval:T→ℝ→Z
  eval_measurable:∀ t,Measurable (fun x=>eval x t)
  sample:ℕ→Marks→T
  sample_measurable:∀ n,Measurable (sample n)
  literal:∀ (n:ℕ) (p:Bias),0<a (n+1)→∀ᵐ m ∂markLaw,
    h (eval (sample n m) (linearTime a p (n+1)))=literalSource.encode n (configuration p m)
  limit:ProbabilityMeasure T
  weak:Tendsto (fun n=>originalMarks.map (sample n)) atTop (𝓝 limit)
  distance:∀ x y,GPSClockDistance.whole (eval x) (eval y)≤ENNReal.ofReal (dist x y)
  fixed:∀t,∀ᵐ x ∂(limit:Measure T),ContinuousAt (eval x) t

variable {h:Z≃ₜBound}{a:ℕ→ℝ}
theorem Published98.common_parts (P:Published98 h a T) [MetrizableSpace Bound]
    {k:ℕ→ℕ}(big:Tendsto k atTop atTop) {s u:ℕ→ℝ} {a₀ b₀:ℝ}
    (sa:Tendsto s atTop (𝓝 a₀)) (ub:Tendsto u atTop (𝓝 b₀)):
    Tendsto (fun n=>(originalMarks.map (P.sample (k n))).map (fun x=>(h (P.eval x (s n)),h (P.eval x (u n)))))
     atTop (𝓝 (P.limit.map (fun x=>(h (P.eval x a₀),h (P.eval x b₀))))) := by
  let G (t:ℝ)(x:T):=h (P.eval x t)
  have B(t:ℝ):Measurable (G t):=h.continuous.measurable.comp (P.eval_measurable t)
  let bad:Set T:={x|¬(ContinuousAt (P.eval x) a₀ ∧ ContinuousAt (P.eval x) b₀)}
  have null:(P.limit:Measure T) bad=0:=ae_iff.mp ((P.fixed a₀).and (P.fixed b₀))
  apply tendsto_probabilityMeasure_of_varying_map (P.weak.comp big)
    (fun n x=>(G (s n) x,G (u n) x)) (fun x=>(G a₀ x,G b₀ x))
    (fun n=>⟨(B (s n)).prodMk (B (u n)),rfl⟩) ⟨(B a₀).prodMk (B b₀),rfl⟩ bad null
  intro l x y inc conv ok
  have cy:ContinuousAt (P.eval y) a₀ ∧ ContinuousAt (P.eval y) b₀:=not_not.mp ok
  exact (h.continuous.continuousAt.tendsto.comp
      (GPSClockDistance.read_whole P.distance conv (sa.comp inc) cy.1)).prodMk_nhds
    (h.continuous.continuousAt.tendsto.comp
      (GPSClockDistance.read_whole P.distance conv (ub.comp inc) cy.2))

theorem Published98.literal_pair (P:Published98 h a T) [MetrizableSpace Bound]
    (r:ℝ)(p q:Bias)(ap:0<a (integerRadius r)):
    (originalMarks.map (P.sample ⌊r⌋₊)).map (fun x=>(h (P.eval x (linearTime a p (integerRadius r))),
      h (P.eval x (linearTime a q (integerRadius r)))))=literalSource.pairOf ⌊r⌋₊ p q := by
  apply Subtype.ext
  let s:=linearTime a p (integerRadius r)
  let t:=linearTime a q (integerRadius r)
  have B:Measurable (fun x=>(h (P.eval x s),h (P.eval x t))):=
    (h.continuous.measurable.comp (P.eval_measurable s)).prodMk (h.continuous.measurable.comp (P.eval_measurable t))
  change (markLaw.map (P.sample ⌊r⌋₊)).map (fun x=>(h (P.eval x s),h (P.eval x t)))=
      (markLaw.map (setPair p q)).map (literalSource.two _)
  rw [Measure.map_map B (P.sample_measurable _),Measure.map_map (literalSource.measurable_two _) (measurable_setPair p q)]
  apply Measure.map_congr
  filter_upwards [P.literal ⌊r⌋₊ p ap,P.literal ⌊r⌋₊ q ap] with m first last
  exact Prod.ext first last

theorem Published98.moving_physical_pair (P:Published98 h a T){d:ℝ}
    (dp:0<d)(sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))(t:ℝ):
    ∃ Q:ProbabilityMeasure (Bound×State),∀ H:NearCriticalSpatialPath t,∀(R:ℕ→ℝ)(rp:∀i,0<R i),
      Tendsto R atTop atTop → Tendsto (fun i=>ProbabilityMeasure.map
        (⟨shortcutUniformProduct,inferInstance⟩:ProbabilityMeasure (Site→ℝ))
        (fun z=>(boundaryFullEncode (R i) (rp i) (shortcutThresholdConfig critical z),
         GPSPlane.encode (R i) (rp i) (shortcutThresholdConfig (H.p (R i)) z)))) atTop (𝓝 Q) := by
  let : MetrizableSpace Bound:=h.symm.isEmbedding.metrizableSpace
  let U:=P.limit.map (fun x=>(h (P.eval x 0),h (P.eval x (t*d))))
  have near:Tendsto (fun x:Mesh=>literalSource.pairOf ⌊x.1.val⌋₊ critical x.2) (linearWindow t) (𝓝 U):=by
    apply tendsto_of_seq_tendsto
    intro x moving
    have big:=(radius_in_linearWindow t).comp moving
    have zero:Tendsto (fun n=>linearTime a critical (integerRadius (x n).1.val)) atTop (𝓝 0):=
      tendsto_const_nhds.congr (fun n=>by simp [linearTime,critical])
    apply (P.common_parts (tendsto_nat_floor_atTop.comp big) zero ((roaming_disk_time sharp t).comp moving)).congr'
    filter_upwards [(integerRadius_diverges.comp big).eventually (positive_of_sharp dp sharp)] with n hn
    exact P.literal_pair _ _ _ hn
  obtain ⟨Q,raw⟩:=mixed_from_shared_integer_pairs t U near
  refine ⟨Q,fun H R rp big=>?_⟩
  apply (raw.comp (path_linearWindow H R rp big)).congr
  intro i
  exact (mixed_labels_exact (R i) (rp i) critical (H.p (R i))).symm
#print axioms Published98.common_parts
#print axioms Published98.literal_pair
#print axioms Published98.moving_physical_pair
end KiwiLean.R404.Triangular.DiskThreshold
