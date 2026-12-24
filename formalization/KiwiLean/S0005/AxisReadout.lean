import KiwiLean.S0005.AxisRecovery
import KiwiLean.S0005.AxisUnweight
import KiwiLean.S0005.AxisLaw

/-! # Recovering the joint occupation of squared radius and scalar direction

The input consists of the probability law of x under uniform unit time.
The output has the weak Borel structure. The moment identities remain
explicit hypotheses, to be supplied by the Brownian dynamics. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open Set MeasureTheory Fold Filter Topology
set_option autoImplicit false

def read (f : C(Segment,ℂ)) (ν : ScalarLaw) := ∫ y, f y ∂(ν : Measure Segment)

theorem read_cont (f : C(Segment,ℂ)) : Continuous (read f) := by
  rw [continuous_iff_continuousAt]
  intro ν
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 ν)) (BoundedContinuousFunction.mkOfCompact f)

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {r : ℝ → Ω → ℝ} {x : ℝ → Ω → Segment} {g : Ω → Y} {d : ℕ}

def observe (x : ℝ → Ω → Segment) (ω : Ω) : ScalarLaw := unitTime.map (fun t => x t ω)

def level (μ : Measure Ω) (g : Ω → Y) (r : ℝ → Ω → ℝ) (x : ℝ → Ω → Segment) (p : ℕ) :=
  ∀ f, seen μ g (fun t ω => (r t ω:ℂ)^p) x f

abbrev scalarData (r : ℝ → Ω → ℝ) (x : ℝ → Ω → Segment) :=
  Data.path r (fun t ω => (x t ω:ℝ))

theorem level.u {p : ℕ} (a : level μ g r x p) (k : ℤ) :
    Recoverable μ g ((scalarData r x).U ⟨p,k⟩) :=
  a (character k)

theorem level.v {p : ℕ} (a : level μ g r x p) (k : ℤ) :
    Recoverable μ g ((scalarData r x).V ⟨p,k⟩) := by
  let f : C(Segment,ℂ) := ⟨fun y => (y:ℝ),by fun_prop⟩
  apply Recoverable.congr (a (f * character k))
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards with t
  exact mul_left_comm _ _ _

theorem level.w {p : ℕ} (a : level μ g r x p) (k : ℤ) :
    Recoverable μ g ((scalarData r x).W ⟨p,k⟩) := by
  apply Recoverable.congr (a (belt * character k))
  filter_upwards with ω
  apply integral_congr_ae
  filter_upwards with t
  exact mul_left_comm _ _ _

theorem all_levels [IsProbabilityMeasure μ]
    (mx : ∀ ω, Measurable (fun t => x t ω))
    (cr : ∀ᵐ ω ∂μ, ContinuousOn (fun t => r t ω) (Icc 0 1))
    (hx : ∀ᵐ ω ∂μ, ∀ᵐ t ∂time, weight (x t ω) ≠ 0)
    (h : Moments μ (scalarData r x) d)
    (base : level μ g r x 0) (p : ℕ) : level μ g r x p := by
  induction p with
  | zero => exact base
  | succ p ih =>
    intro f
    apply unweight _ mx hx _ f
    · filter_upwards [cr] with ω c
      exact ((Complex.continuous_ofReal.comp_continuousOn c).pow _).integrableOn_compact isCompact_Icc
    intro k
    apply (h.step p base.u base.v base.w ih.u ih.v ih.w k).congr
    filter_upwards with ω
    apply integral_congr_ae
    filter_upwards with t
    change (weight (x t ω):ℂ) * ((r t ω:ℂ)^(p+1) * wave k (x t ω)) =
      (r t ω:ℂ)^(p+1) * (weight (x t ω):ℂ) * wave k (x t ω)
    ring

theorem readout [IsProbabilityMeasure μ]
    (mx : ∀ ω, Measurable (fun t => x t ω))
    (mr : ∀ ω, Measurable (fun t => r t ω))
    (cr : ∀ᵐ ω ∂μ, ContinuousOn (fun t => r t ω) (Icc 0 1))
    (hx : ∀ᵐ ω ∂μ, ∀ᵐ t ∂time, weight (x t ω) ≠ 0)
    (h : Moments μ (scalarData r x) d) :
    ∃ D : ScalarLaw → AxisLaw, @Measurable _ _ (borel ScalarLaw) (borel AxisLaw) D ∧
      ∀ᵐ ω ∂μ, D (observe x ω) = joint (fun t => r t ω) (fun t => x t ω) := by
  let : MeasurableSpace ScalarLaw := borel ScalarLaw
  have : BorelSpace ScalarLaw := ⟨rfl⟩
  have base : level μ (observe x) r x 0 := by
    intro f
    refine ⟨read f,(read_cont f).measurable,?_⟩
    filter_upwards with ω
    rw [observe,read,ProbabilityMeasure.toMeasure_map,
      integral_map (mx ω).aemeasurable f.continuous.aestronglyMeasurable]
    simp only [pow_zero,one_mul]
    rfl
  let mon (q : ℕ) : C(Segment,ℂ) := ⟨fun y => ((y:ℝ):ℂ)^q,by fun_prop⟩
  have a (i : ℕ × ℕ) : Recoverable μ (observe x)
      (fun ω => powers (joint (fun t => r t ω) (fun t => x t ω)) i) := by
    apply Recoverable.congr (all_levels mx cr hx h base i.1 (mon i.2))
    exact Eventually.of_forall fun ω => (joint_powers (mr ω) (mx ω) i).symm
  choose f mf hf using a
  obtain ⟨D,m,dec⟩ := inverse_powers
  refine ⟨fun y => D (fun i => f i y),m.comp (Measurable.of_eval (f := fun y i => f i y) mf),?_⟩
  filter_upwards [cr,ae_all_iff.mpr hf] with ω c e
  rw [funext e]
  exact dec _ (joint_bounded (mr ω) (mx ω) c)

#print axioms readout
end KiwiLean.S0005.Axis
