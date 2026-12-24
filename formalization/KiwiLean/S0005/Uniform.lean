import KiwiLean.S0005.Ranked

/-! S0005. One Borel decoder works on every probability space.
The events expressing success of individual Fourier-mode decoders
are measurable for the coordinate σ-algebra on stopped paths. Their
probabilities are fixed by the independent Gaussian increments. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Filter Observations
set_option autoImplicit false

universe u

namespace ModeCode

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ → Ω → ℂ}

def lowModes (W : ℝ → Ω → ℂ) (ω : Ω) (k : ℤ) := (path W).U ⟨0,k⟩ ω

def code (p : ℝ → ℂ) (i : Mode) : ℂ := rawPath 1 .unit [i] p

theorem code_eq (h : Brownian μ W) (i : Mode) :
    ∀ᵐ ω ∂μ, code (history W 1 ω) i = (path W).U i ω := by
  filter_upwards [h.rawPath_history ⟨zero_le_one,le_rfl⟩ .unit [i]] with ω eq
  change rawPath 1 .unit [i] (history W 1 ω) = _
  rw [Function.comp_apply,raw,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    show (atTime W 1).A Mode.unit ω = 1 from Mode.unit_H _,one_mul] at eq
  exact eq

theorem event_iff (h : Brownian μ W) (i : Mode) {f : (ℤ → ℂ) → ℂ} (mf : Measurable f) :
    (∀ᵐ ω ∂μ, f (lowModes W ω) = (path W).U i ω) ↔
      ∀ᵐ p ∂μ.map (history W 1), f (fun k => code p ⟨0,k⟩) = code p i := by
  have c (a : Mode) : Measurable (fun p => code p a) := rawPath_meas 1 .unit [a]
  have e : MeasurableSet {p | f (fun k => code p ⟨0,k⟩) = code p i} :=
    measurableSet_eq_fun (mf.comp (Measurable.of_eval (f := fun p k => code p ⟨0,k⟩)
      (fun _ => c _))) (c i)
  rw [ae_map_iff (h.history_meas 1).aemeasurable e]
  apply eventually_congr
  filter_upwards [code_eq h i,ae_all_iff.mpr (fun k : ℤ => code_eq h ⟨0,k⟩)] with ω a b
  rw [a,show (fun k => code (history W 1 ω) ⟨0,k⟩) = lowModes W ω from funext b]

theorem uniform_modes (i : Mode) :
    ∃ f : (ℤ → ℂ) → ℂ, Measurable f ∧
      ∀ {Λ : Type u} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
        {V : ℝ → Λ → ℂ}, Brownian ν V →
          ∀ᵐ ω ∂ν, f (lowModes V ω) = (path V).U i ω := by
  by_cases a : ∃ (Λ : Type u) (_ : MeasurableSpace Λ) (ν : Measure Λ)
      (_ : IsProbabilityMeasure ν) (V : ℝ → Λ → ℂ), Brownian ν V
  · obtain ⟨Λ,m,ν,q,V,h⟩ := a
    have d := h.dynkin_of_compensated h.compensated
    have b (k : ℤ) : Recoverable ν (lowModes V) ((path V).U ⟨0,k⟩) :=
      ⟨_,measurable_pi_apply k,Eventually.of_forall fun _ => rfl⟩
    obtain ⟨f,mf,s⟩ := d.recover b i
    refine ⟨f,mf,?_⟩
    intro Γ _ ρ _ Z k
    rw [event_iff k i mf,k.path_law_unique h]
    exact (event_iff h i mf).mp s
  refine ⟨fun _ => 0,measurable_const,?_⟩
  intro Γ m ρ q Z k
  exact (a ⟨Γ,m,ρ,q,Z,k⟩).elim

end ModeCode

open ModeCode

/-- Uniform recovery of planar occupation from angular occupation. -/
theorem uniform_recovery :
    ∃ D : AngularLaw → PlaneLaw, @Measurable _ _ (borel AngularLaw) (borel PlaneLaw) D ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {W : ℝ → Ω → ℂ}, Brownian μ W →
          ∀ᵐ ω ∂μ, D (angular (fun s => W s ω)) = occupation (fun s => W s ω) := by
  let : MeasurableSpace AngularLaw := borel AngularLaw
  let : BorelSpace AngularLaw := ⟨rfl⟩
  let F (ν : AngularLaw) (k : ℤ) := fourier k ν
  have mF : Measurable F := Measurable.of_eval (fun k => (fourier_continuous k).measurable)
  let mode (i : ℕ × ℕ) : Mode := ⟨i.1+i.2,(i.1:ℤ)-i.2⟩
  choose f mf s using fun i => uniform_modes.{u} (mode i)
  obtain ⟨D,m,dec⟩ := plane_decoder
  refine ⟨fun ν => D (fun i => f i (F ν)),Measurable.comp m (Measurable.of_eval
    (f := fun ν i => f i (F ν)) (fun i => (mf i).comp mF)),?_⟩
  intro Ω _ μ _ W h
  filter_upwards [h.continuous,ae_all_iff.mpr (fun i => s i h),
    ae_all_iff.mpr h.angular_coeff] with ω c eq a
  have e : F (angular (fun t => W t ω)) = lowModes W ω := funext a
  have v : (fun i => f i (lowModes W ω)) = moments (occupation (fun t => W t ω)) := by
    funext i
    rw [moment_occupation (h.path_measurable ω)]
    exact eq i
  rw [e,v]
  exact dec _ (bounded_occupation (h.path_measurable ω) c)

/-- Uniform recovery of the compact trace. -/
theorem uniform_trace :
    ∃ T : AngularLaw → Trace, @Measurable _ _ (borel AngularLaw) (borel Trace) T ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {W : ℝ → Ω → ℂ}, Brownian μ W →
          ∀ᵐ ω ∂μ, (T (angular (fun s => W s ω)) : Set ℂ) =
            (fun t => W t ω) '' Icc (0:ℝ) 1 := by
  obtain ⟨D,m,dec⟩ := uniform_recovery.{u}
  refine ⟨traceDecoder ∘ D,measurable_traceDecoder.comp m,?_⟩
  intro Ω _ μ _ W h
  filter_upwards [h.continuous,dec h] with ω c e
  rw [Function.comp_apply,e,traceDecoder_occupation (h.path_measurable ω) c]

#print axioms uniform_recovery
#print axioms uniform_trace
end KiwiLean.S0005
