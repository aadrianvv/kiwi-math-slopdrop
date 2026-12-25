import KiwiLean.R404.Dec25CorridorRegularStateEvents
import KiwiLean.R404.Dec25CorridorThresholdCoupling
import KiwiLean.R404.Dec25CorridorMovingRoom

/-! A topology-valued microscopic experiment and its microscopic
Boolean observation are both read from one random sample. If the
observation on ONE common state coupling converges to a measurable
function of the limiting state, the same statement holds on every
other such state coupling, even on a different probability space.
No convergence of conditional measures or continuity of that Boolean
function is assumed. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology Classical

private theorem transported_error {Ω X:Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ:Measure Ω}{ν:Measure X}{s:Ω→X}(law:MeasurePreserving s μ ν)
    (U V:Set X)(u:MeasurableSet U)(v:MeasurableSet V):
    μ.real (errors (s ⁻¹' U) (s ⁻¹' V))=ν.real (errors U V):=
  law.measureReal_preimage ((u.diff v).union (v.diff u)).nullMeasurableSet

theorem single_coupling_read {Ω Ω' Ξ X:Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ξ] [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ:Measure Ω) [IsFiniteMeasure μ] (μ':Measure Ω') [IsFiniteMeasure μ']
    (σ:Measure Ξ)(ν:Measure X)[IsFiniteMeasure ν]
    (F:ℕ→Ω→Ξ)(G:ℕ→Ω'→Ξ)(encode:ℕ→Ξ→X)(me:∀n,Measurable (encode n))
    (hf:∀n,MeasurePreserving (F n) μ σ)(hg:∀n,MeasurePreserving (G n) μ' σ)
    (S:Ω→X)(T:Ω'→X)(s:MeasurePreserving S μ ν)(t:MeasurePreserving T μ' ν)
    (fs:∀ᵐ w ∂μ,Tendsto (fun n=>encode n (F n w)) atTop (𝓝 (S w)))
    (gt:∀ᵐ w ∂μ',Tendsto (fun n=>encode n (G n w)) atTop (𝓝 (T w)))
    (A:ℕ→Set Ξ)(am:∀n,MeasurableSet (A n))(U:Set X)(um:MeasurableSet U)
    (one:Tendsto (fun n=>μ.real (errors (F n ⁻¹' A n) (S ⁻¹' U))) atTop (𝓝 0)):
    Tendsto (fun n=>μ'.real (errors (G n ⁻¹' A n) (T ⁻¹' U))) atTop (𝓝 0):=by
  apply tendsto_order.mpr
  constructor
  · intro l hl;exact .of_forall fun _=>hl.trans_le measureReal_nonneg
  intro ε ep
  have sm:0<ε/6:=by linarith
  obtain ⟨f,r,nul,near⟩:=regular_state_test ν U um sm
  let V:Set X:={x|f x<r}
  let W:=fun n=>encode n ⁻¹' V
  have mv:MeasurableSet V:=measurableSet_lt f.continuous.measurable measurable_const
  have cv0:=scalar_threshold_on_coupling μ ν (fun n=>encode n ∘ F n) S
    (fun n=>(me n).comp (hf n).measurable) s fs f r nul
  have cv1:=scalar_threshold_on_coupling μ' ν (fun n=>encode n ∘ G n) T
    (fun n=>(me n).comp (hg n).measurable) t gt f r nul
  have z0:=transported_error s U V um mv
  have z1:=transported_error t V U mv um
  rw [show errors V U=errors U V from union_comm ..] at z1
  filter_upwards [one.eventually_lt_const sm,cv0.eventually_lt_const sm,cv1.eventually_lt_const sm] with n a b c
  have same:μ'.real (errors (G n ⁻¹' A n) (G n ⁻¹' W n))=
      μ.real (errors (F n ⁻¹' A n) (F n ⁻¹' W n)):=
    (transported_error (hg n) (A n) (W n) (am n) (me n mv)).trans
      (transported_error (hf n) (A n) (W n) (am n) (me n mv)).symm
  have l1:=errors_triangle μ (F n ⁻¹' A n) (S ⁻¹' U) (F n ⁻¹' W n)
  have l2:=errors_triangle μ (S ⁻¹' U) (S ⁻¹' V) (F n ⁻¹' W n)
  have r1:=errors_triangle μ' (G n ⁻¹' A n) (G n ⁻¹' W n) (T ⁻¹' U)
  have r2:=errors_triangle μ' (G n ⁻¹' W n) (T ⁻¹' V) (T ⁻¹' U)
  rw [show errors (S ⁻¹' V) (F n ⁻¹' W n)=errors (F n ⁻¹' W n) (S ⁻¹' V) from union_comm ..] at l2
  change μ.real (errors (F n ⁻¹' W n) (S ⁻¹' V))<ε/6 at b
  change μ'.real (errors (G n ⁻¹' W n) (T ⁻¹' V))<ε/6 at c
  change ν.real (errors U V)<ε/6 at near
  linarith only [a,b,c,near,z0,z1,same,l1,l2,r1,r2,ep]

#print axioms single_coupling_read
end KiwiLean.R404.GPSRoom
end

