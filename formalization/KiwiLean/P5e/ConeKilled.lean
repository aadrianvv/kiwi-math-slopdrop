import KiwiLean.P5e.ConeKernelBounds
import KiwiLean.P5e.ConeInsertion

/-! A killed process adapter. Only deterministic-time normal increments
are needed here. Time is real; no value at a nonpositive time enters a
probabilistic hypothesis. The law of the endpoint is not conditioned. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Set Real Filter Module KiwiLean.P5e.Squash
open scoped ENNReal
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω]

def endpoint (B : ℝ → Ω → E) (v : E) (t : ℝ) (ω : Ω) :=
  (√t)⁻¹ • (B t ω - v)

def increment (B : ℝ → Ω → E) (t : ℝ) (ω : Ω) :=
  (√t)⁻¹ • (B (2*t) ω - B t ω)

def killed (P : Measure Ω) (B : ℝ → Ω → E) (v : E) (S : ℝ → Set Ω) (t : ℝ) :=
  (P.restrict (S t)).map (endpoint B v t)

structure DeterministicLaw (P : Measure Ω) (G : Measure E) (B : ℝ → Ω → E)
    (v : E) (K : Set E) (S : ℝ → Set Ω) : Prop where
  meas : ∀ t, 0 < t → Measurable (B t)
  nested : Antitone S
  outside : ∀ t, 0 < t → ∀ ω ∈ S t, B t ω - v ∉ K
  law : ∀ t, 0 < t → P.map (fun ω ↦ (√t)⁻¹ • B t ω) = G
  fresh : ∀ t, 0 < t → ∀ A C : Set E, MeasurableSet A → MeasurableSet C →
    P ((endpoint B v t ⁻¹' A ∩ increment B t ⁻¹' C) ∩ S t) =
      P (endpoint B v t ⁻¹' A ∩ S t) * G C

variable {P : Measure Ω} {G : Measure E} {B : ℝ → Ω → E} {v : E} {K : Set E}
    {S : ℝ → Set Ω} (h : DeterministicLaw P G B v K S)
include h

theorem DeterministicLaw.end_meas {t : ℝ} (ht : 0 < t) :
    Measurable (endpoint B v t) :=
  measurable_const.smul ((h.meas t ht).sub measurable_const)

theorem DeterministicLaw.mass {t : ℝ} (ht : 0 < t) :
    (killed P B v S t).real univ = P.real (S t) := by
  rw [killed,map_measureReal_apply (h.end_meas ht) MeasurableSet.univ,
    preimage_univ,measureReal_restrict_apply MeasurableSet.univ,univ_inter]

theorem DeterministicLaw.free {t : ℝ} (ht : 0 < t) :
    killed P B v S t ≤ G.map (fun y ↦ (√t)⁻¹ • (-v) + y) := by
  have he : (fun y ↦ (√t)⁻¹ • (-v) + y) ∘ (fun ω ↦ (√t)⁻¹ • B t ω) =
      endpoint B v t := by
    funext ω
    simp [endpoint,sub_eq_add_neg,add_comm]
  have hm : Measurable (fun ω ↦ (√t)⁻¹ • B t ω) := measurable_const.smul (h.meas t ht)
  rw [← h.law t ht,Measure.map_map (g := fun y : E ↦ (√t)⁻¹ • (-v) + y) (by fun_prop) hm,he]
  exact Measure.map_mono Measure.restrict_le_self (h.end_meas ht)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure G]

theorem DeterministicLaw.step {t : ℝ} (ht : 0 < t) :
    killed P B v S (2*t) ≤ ((killed P B v S t).prod G).map blend := by
  have ht' : 0 < 2*t := by positivity
  have hm := h.end_meas ht
  have hi : Measurable (increment B t) :=
    measurable_const.smul ((h.meas _ ht').sub (h.meas _ ht))
  let f := fun ω ↦ (endpoint B v t ω,increment B t ω)
  have hf : Measurable f := hm.prodMk hi
  let : IsFiniteMeasure (killed P B v S t) := by unfold killed; infer_instance
  have hp : (killed P B v S t).prod G = (P.restrict (S t)).map f := by
    refine Measure.prod_eq (fun A C ha hc ↦ ?_)
    rw [killed,Measure.map_apply hf (ha.prod hc),Measure.map_apply hm ha,
      Measure.restrict_apply ((ha.prod hc).preimage hf),Measure.restrict_apply (ha.preimage hm)]
    exact h.fresh t ht A C ha hc
  have he : blend ∘ f = endpoint B v (2*t) := by
    funext ω
    change (√2 : ℝ)⁻¹ • ((√t)⁻¹ • (B t ω-v) + (√t)⁻¹ • (B (2*t) ω-B t ω)) = _
    rw [← smul_add,smul_smul,show B t ω-v+(B (2*t) ω-B t ω) = B (2*t) ω-v by abel,
      endpoint,Real.sqrt_mul (by norm_num),mul_inv]
  rw [hp,Measure.map_map blend_meas hf,he]
  exact Measure.map_mono (Measure.restrict_mono_set P (h.nested (by linarith))) (h.end_meas ht')

variable [FiniteDimensional ℝ E] [ProperSpace E]
    {ν : Measure E} [Measure.InnerRegularCompactLTTop ν] [IsFiniteMeasureOnCompacts ν]

theorem DeterministicLaw.corridor (hk : Pointed K)
    (hd : 2 ≤ finrank ℝ E) (hv : v ∈ interior K) (hn : v ≠ 0)
    (hi : Integrable (fun y ↦ y) G) (hz : (∫ y, y ∂G) = 0)
    (hg : Integrable (fun y ↦ ‖y‖^2) G)
    {A : ℝ} (ha : 0 < A) (ha' : ∀ U : Set E, MeasurableSet U → ν U ≠ ∞ →
      ∀ x : E, G.real {y | blend (x,y) ∈ U} ≤ A*ν.real U)
    {p : ℝ} (hp : 0 < p) (hp' : p < 2)
    (he : ExitPower p (fun t ↦ P.real (S t)))
    (C₀ : ℝ) (hC : 0 ≤ C₀) : Nonempty (Corridor K v p C₀ (killed P B v S)) := by
  let : ∀ t, IsFiniteMeasure (killed P B v S t) := fun _ ↦ by unfold killed; infer_instance
  have hout (t : ℝ) (ht : 1 ≤ t) :
      (killed P B v S t).real Kᶜ = (killed P B v S t).real univ := by
    have hu := zero_lt_one.trans_le ht
    have hm := hk.closed.measurableSet.compl
    have hs : S t ⊆ endpoint B v t ⁻¹' Kᶜ := by
      intro ω hw hw'
      have hx := hk.smul (√t) (by positivity) (endpoint B v t ω) hw'
      rw [endpoint,smul_inv_smul₀ (by positivity)] at hx
      exact h.outside t hu ω hw hx
    rw [h.mass hu,killed,map_measureReal_apply (h.end_meas hu) hm,
      measureReal_restrict_apply (hm.preimage (h.end_meas hu)),inter_eq_self_of_subset_right hs]
  obtain ⟨L,hl⟩ := kernelBounds_of_free v hi hz hg ha ha' hout
    (fun _ ht ↦ h.free ht) (fun _ ht ↦ h.step ht)
  refine hl.corridor hk hd hv hn hp hp' ?_ C₀ hC
  obtain ⟨c,hc,C,hC',hb⟩ := he
  refine ⟨c,hc,C,hC',fun t ht ↦ ?_⟩
  dsimp only
  rw [h.mass (zero_lt_one.trans_le ht)]
  exact hb t ht

#print axioms DeterministicLaw.corridor
end
end KiwiLean.P5e.Cone
