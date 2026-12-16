import KiwiLean.R404.TriangularShortcutAnnulusConvergence
import KiwiLean.R404.TriangularMacroBooleanTests
import Mathlib.Topology.Sequences

/-! R404 §3/SHORTCUTS: common continuum law on every diverging mesh
sequence. The explicit witness is at the level of compatible
quad states and their a.e. convergence; it does not assume any
primitive annulus, pair, or cluster-volume convergence. -/

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology symmDiff

namespace KiwiLean.R404.Triangular

universe u

structure ShortcutQuadSequenceBundle {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State]
    (D : ShortcutQuadTopology State) (ν : Measure State) (R : ℕ → ℝ)
    (p : ℝ → Set.Icc (0 : ℝ) 1) where
  Sample : Type u
  sampleMS : MeasurableSpace Sample
  measure : @Measure Sample sampleMS
  probability : @IsProbabilityMeasure Sample sampleMS measure
  coupling : @ShortcutQuadCoupling Sample State sampleMS _ _ measure D R p
  commonLaw : @MeasurePreserving Sample State sampleMS _ coupling.limit measure ν

def ShortcutQuadCofinalCouplings {State : Type u}
    [TopologicalSpace State] [MeasurableSpace State]
    (D : ShortcutQuadTopology State) (ν : Measure State) (p : ℝ → Set.Icc (0 : ℝ) 1) : Prop :=
  ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop → Nonempty (ShortcutQuadSequenceBundle D ν R p)

theorem shortcut_tendsto_atTop_of_positive_sequences
    {Y : Type*} {f : ℝ → Y} {l : Filter Y}
    (h : ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop → Tendsto (f ∘ R) atTop l) :
    Tendsto f atTop l := by
  apply Filter.tendsto_iff_seq_tendsto.2
  intro R hR
  let R' (n : ℕ) := max (R n) 1
  have hR' : R =ᶠ[atTop] R' :=
    ((tendsto_atTop.1 hR) 1).mono (fun n hn => (max_eq_left hn).symm)
  exact (h R' (fun n => zero_lt_one.trans_le (le_max_right _ _)) (hR.congr' hR')).congr' (hR'.fun_comp f).symm

def ShortcutQuadCoupling.decisionLaw {X State : Type*} [MeasurableSpace X] [TopologicalSpace State]
    [MeasurableSpace State] {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ}
    {p : ℝ → Set.Icc (0 : ℝ) 1} (K : ShortcutQuadCoupling μ D R p) (n : ℕ) :
    Measure (Config × State) := μ.map (fun x => (K.config n x,K.limit x))

instance ShortcutQuadCoupling.decisionLaw_finite {X State : Type*} [MeasurableSpace X] [TopologicalSpace State]
    [MeasurableSpace State] {μ : Measure X} [IsFiniteMeasure μ] {D : ShortcutQuadTopology State} {R : ℕ → ℝ}
    {p : ℝ → Set.Icc (0 : ℝ) 1} (K : ShortcutQuadCoupling μ D R p) (n : ℕ) :
    IsFiniteMeasure (K.decisionLaw n) := by unfold ShortcutQuadCoupling.decisionLaw; infer_instance

theorem ShortcutQuadCoupling.decisionLaw_fst {X State : Type*} [MeasurableSpace X] [TopologicalSpace State]
    [MeasurableSpace State] {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ}
    {p : ℝ → Set.Icc (0 : ℝ) 1} (K : ShortcutQuadCoupling μ D R p) (n : ℕ) :
    MeasurePreserving Prod.fst (K.decisionLaw n) (siteLaw (p (R n))) := by
  refine ⟨measurable_fst,?_⟩
  rw [ShortcutQuadCoupling.decisionLaw,Measure.map_map measurable_fst
    ((K.law n).measurable.prodMk K.limit_measurable)]
  exact (K.law n).map_eq

theorem ShortcutQuadCoupling.decisionLaw_snd {X State : Type*} [MeasurableSpace X] [TopologicalSpace State]
    [MeasurableSpace State] {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ}
    {p : ℝ → Set.Icc (0 : ℝ) 1} (K : ShortcutQuadCoupling μ D R p) {ν : Measure State}
    (hLaw : MeasurePreserving K.limit μ ν) (n : ℕ) :
    MeasurePreserving Prod.snd (K.decisionLaw n) ν := by
  refine ⟨measurable_snd,?_⟩
  rw [ShortcutQuadCoupling.decisionLaw,Measure.map_map measurable_snd
    ((K.law n).measurable.prodMk K.limit_measurable)]
  exact hLaw.map_eq

theorem ShortcutQuadCoupling.decisionLaw_mismatch {X State : Type*}
    [MeasurableSpace X] [TopologicalSpace State] [MeasurableSpace State]
    {μ : Measure X} {D : ShortcutQuadTopology State} {R : ℕ → ℝ} {p : ℝ → Set.Icc (0 : ℝ) 1}
    (K : ShortcutQuadCoupling μ D R p) (n : ℕ) {A : Set Config} (hA : MeasurableSet A)
    {B : Set State} (hB : MeasurableSet B) :
    (K.decisionLaw n).real (couplingMismatch A B) = μ.real ((K.config n ⁻¹' A) ∆ (K.limit ⁻¹' B)) := by
  rw [ShortcutQuadCoupling.decisionLaw,couplingMismatch,map_measureReal_apply ((K.law n).measurable.prodMk K.limit_measurable)
    ((hA.preimage measurable_fst).symmDiff (hB.preimage measurable_snd))]
  rfl

#print axioms shortcut_tendsto_atTop_of_positive_sequences
#print axioms ShortcutQuadCoupling.decisionLaw_mismatch

end KiwiLean.R404.Triangular
