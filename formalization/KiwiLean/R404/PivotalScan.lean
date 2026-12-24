import KiwiLean.R404.PivotalOneBlock
import KiwiLean.R404.FiniteBernoulliRusso

/-! # The center-pivotal martingale for a marked crossing

Every remaining domain contains zero. Consequently a change to the
center bit preserves the entire exploration history. A second use
of crossing preservation gives the pivotal identity on every branch.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open MeasureTheory Set KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy

def price (Q : Quad) := (siteLaw critical).real (pivotal Q.event 0)
def pivotHit (Q : Quad) := (pivotal Q.event 0).indicator (fun _ => (1:ℝ))

private theorem untouched {ι : Type} {x y : ι} (h : x ≠ y) (a : ι → Bool) :
    flipAt y a x = a x := by
  classical
  exact Function.update_of_ne h _ _

theorem local_pivot (Q : Quad) {ω ν : Config} (he : ∀ i ∈ Q.sites, ω i = ν i) :
    ω ∈ pivotal Q.event 0 ↔ ν ∈ pivotal Q.event 0 := by
  have eq : ∀ i ∈ Q.sites, flipAt 0 ω i = flipAt 0 ν i := by
    intro i hi
    by_cases h : i = 0
    · subst i
      simp [flipAt,he _ hi]
    rw [untouched h,untouched h,he _ hi]
  simp only [pivotal,mem_ofPred,Q.local_event ω ν he,Q.local_event _ _ eq]

theorem pivot_measurable (Q : Quad) : MeasurableSet (pivotal Q.event 0) := by
  classical
  let f := fun ω => decide (ω ∈ pivotal Q.event 0)
  have m : Measurable f := by
    apply finite_local_measurable Q.domain.1
    intro ω ν he
    simp only [f,local_pivot Q he]
  have pull : pivotal Q.event 0 = f ⁻¹' {true} := by ext ω;simp [f]
  rw [pull]
  exact (measurableSet_singleton true).preimage m

theorem pivot_fresh (Q : Quad) {E : Set Config} (me : MeasurableSet E)
    (fresh : Fresh E Q.sites) :
    (∫ ω in E, pivotHit Q ω ∂siteLaw critical) = (siteLaw critical).real E * price Q := by
  rw [pivotHit,integral_indicator (pivot_measurable Q),
    Measure.restrict_restrict (pivot_measurable Q),inter_comm,setIntegral_const,smul_eq_mul,mul_one]
  have mp := refresh_preserves Q.sites
  have pull : (fun p : Config × Config => refresh Q.sites p.1 p.2) ⁻¹' (E ∩ pivotal Q.event 0) =
      E ×ˢ pivotal Q.event 0 := by
    ext p
    have l := fresh (refresh Q.sites p.1 p.2) p.1 (fun x hx => refresh_out hx p.1 p.2)
    have r := local_pivot Q (ω := refresh Q.sites p.1 p.2) (ν := p.2)
      (fun x hx => refresh_in hx p.1 p.2)
    exact and_congr l r
  rw [← mp.measureReal_preimage (me.inter (pivot_measurable Q)).nullMeasurableSet,pull,
      measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

variable {Q : Quad} (S : Scan Q)

theorem pivot_preserve (ω : Config) :
    ω ∈ pivotal Q.event 0 ↔ ω ∈ pivotal (S.final ω).event 0 := by
  have eq : S.final ω = S.final (flipAt 0 ω) := by
    apply S.untouched
    intro x _ out
    have ne : x ≠ 0 := by rintro rfl; exact out (S.final ω).domain.2.1
    rw [untouched ne]
  have flip := S.crossing (flipAt 0 ω)
  rw [← eq] at flip
  exact not_congr (iff_congr (S.crossing ω) flip)

theorem pivot_martingale {B₀ : Block} (start : Fresh B₀.cell Q.sites)
    (me : MeasurableSet B₀.cell) :
    B₀.total (fun ω => price (S.final ω)) = B₀.mass * price Q := by
  let V := S.survey start
  have vi : IntegrableOn (fun ω => price (S.final ω)) B₀.cell (siteLaw critical) := by
    simpa only [Scan.survey_final] using (S.survey start).integrable price
  have pi : IntegrableOn (pivotHit Q) B₀.cell (siteLaw critical) :=
    ((integrable_const _).indicator (pivot_measurable Q)).integrableOn
  rw [← show B₀.total (pivotHit Q) = B₀.mass * price Q from pivot_fresh Q me start,
    V.partition vi,V.partition pi]
  apply Finset.sum_congr rfl
  intro i _
  have br := V.measurable_branch me i
  have eq (ω : Config) (mem : ω ∈ V.branch i) : S.final ω = V.last i := by
    rw [← S.survey_final start]
    change V.last (V.label ω) = _
    rw [show V.label ω = i from mem.2]
  have a : EqOn (fun ω => price (S.final ω)) (fun _ => price (V.last i)) (V.branch i) :=
    fun ω mem => congrArg price (eq ω mem)
  have b : EqOn (pivotHit Q) (pivotHit (V.last i)) (V.branch i) := by
    intro ω mem
    have e := pivot_preserve S ω
    rw [eq ω mem] at e
    by_cases hit : ω ∈ pivotal Q.event 0
    · rw [pivotHit,pivotHit,indicator_of_mem hit,indicator_of_mem (e.mp hit)]
    rw [pivotHit,pivotHit,indicator_of_notMem hit,indicator_of_notMem (mt e.mpr hit)]
  rw [setIntegral_congr_fun br a,setIntegral_const,smul_eq_mul,
    setIntegral_congr_fun br b,pivot_fresh (V.last i) br (V.left i)]

#print axioms pivot_martingale
end KiwiLean.R404.Triangular.PivotalAngle
