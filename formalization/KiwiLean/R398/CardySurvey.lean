import KiwiLean.R398.CardyCrossing

/-!
# The fresh crossing martingale on a finite stopped history

The only crossing identity in the data is pathwise: after revealing the
tiles, the original crossing occurs precisely when the updated crossing
occurs. Conditional expectation preservation is proved, not assumed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

structure Survey (B₀ : Block) where
  start : Quad
  fresh : Fresh B₀.cell start.sites
  count : ℕ
  label : Config → Fin count
  measurable : Measurable label
  last : Fin count → Quad
  left : ∀ i, Fresh (B₀.cell ∩ {ω | label ω = i}) (last i).sites
  preserve : ∀ ω ∈ B₀.cell, ω ∈ start.event ↔ ω ∈ (last (label ω)).event

namespace Survey

variable {B₀ : Block} (S : Survey B₀)

def branch (i : Fin S.count) := B₀.cell ∩ {ω | S.label ω = i}
def final (ω : Config) := S.last (S.label ω)

theorem measurable_branch (me : MeasurableSet B₀.cell) (i : Fin S.count) :
    MeasurableSet (S.branch i) := me.inter (measurableSet_eq_fun S.measurable measurable_const)

theorem integrable (f : Quad → ℝ) :
    IntegrableOn (fun ω => f (S.final ω)) B₀.cell (siteLaw critical) := by
  obtain ⟨C,b⟩ := (finite_range (fun i => ‖f (S.last i)‖)).bddAbove
  have m : Measurable (fun ω => f (S.final ω)) :=
    (measurable_of_countable (fun i => f (S.last i))).comp S.measurable
  exact (Integrable.mono' (integrable_const C) m.aestronglyMeasurable
    (Eventually.of_forall fun ω => b ⟨S.label ω,rfl⟩)).integrableOn

theorem partition {f : Config → ℝ} (fi : IntegrableOn f B₀.cell (siteLaw critical)) :
    B₀.total f = ∑ i, ∫ ω in S.branch i, f ω ∂siteLaw critical := by
  let E := fun i => {ω | S.label ω = i}
  have me (i : Fin S.count) : MeasurableSet (E i) :=
    measurableSet_eq_fun S.measurable measurable_const
  have eq (i : Fin S.count) : (∫ ω in S.branch i, f ω ∂siteLaw critical) =
      ∫ ω in B₀.cell, (E i).indicator f ω ∂siteLaw critical := by
    rw [integral_indicator (me i),Measure.restrict_restrict (me i),inter_comm]
    rfl
  have single (ω : Config) : ∑ i, (E i).indicator f ω = f ω := by
    rw [Finset.sum_eq_single (S.label ω)]
    · exact indicator_of_mem (by rfl : ω ∈ E (S.label ω)) _
    · intro i _ ne
      exact indicator_of_notMem (show ω ∉ E i from Ne.symm ne) _
    · simp
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i _ => Integrable.indicator fi (me i))]
  simp_rw [single]
  rfl

theorem martingale (me : MeasurableSet B₀.cell) :
    B₀.total (fun ω => (S.final ω).prob) = B₀.mass * S.start.prob := by
  rw [← show B₀.total (hit S.start) = B₀.mass * S.start.prob from S.start.hit_fresh me S.fresh,
    S.partition (S.integrable Quad.prob),S.partition S.start.integrable_hit.integrableOn]
  apply Finset.sum_congr rfl
  intro i _
  have br := S.measurable_branch me i
  have eq : EqOn (fun ω => (S.final ω).prob) (fun _ => (S.last i).prob) (S.branch i) := by
    intro ω mem
    change (S.last (S.label ω)).prob = _
    rw [show S.label ω = i from mem.2]
  have same : EqOn (hit S.start) (hit (S.last i)) (S.branch i) := by
    intro ω mem
    have e := S.preserve ω mem.1
    rw [show S.label ω = i from mem.2] at e
    by_cases h : ω ∈ S.start.event
    · rw [hit,hit,indicator_of_mem h,indicator_of_mem (e.mp h)]
    · rw [hit,hit,indicator_of_notMem h,indicator_of_notMem (mt e.mpr h)]
  rw [setIntegral_congr_fun br eq,setIntegral_const,smul_eq_mul,
    setIntegral_congr_fun br same,(S.last i).hit_fresh br (S.left i)]

end Survey

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
