import KiwiLean.R403Koopman
import KiwiLean.R403PhaseSupport

/-! R403 Part II, equation (5): normal spectral support masses are
superadditive after subtracting the total mass. This is purely a consequence
of multiplying bounded maximal phases, before introducing any trace. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ComplexConjugate
noncomputable section

namespace KiwiLean.R403.Transfer.Action

variable {E X I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    (a : Action E μ) (t : I → E)

local notation "H" => Lp ℂ 2 μ

def normalWeight (g : E) (i : I) : ℂ :=
  Complex.exp ((↑(inner ℝ (t i) g)) * Complex.I)

omit [MeasurableSpace E] in
lemma normalWeight_norm (g : E) (i : I) : ‖normalWeight t g i‖ = 1 := by
  simp [normalWeight, Complex.norm_exp]

omit [MeasurableSpace E] in
lemma normalWeight_add (g h : E) (i : I) :
    normalWeight t (g+h) i = normalWeight t g i * normalWeight t h i := by
  simp [normalWeight,inner_add_right,add_mul,Complex.exp_add]

def normalSpace (g : E) : Submodule ℂ H :=
  ⨅ i : I, (a.koopman (t i) - normalWeight t g i • ContinuousLinearMap.id ℂ H).ker

lemma normalSpace_iff (g : E) (f : H) :
    f ∈ normalSpace a t g ↔ ∀ i, ∀ᵐ ω ∂μ, f (a.τ (t i) ω) = normalWeight t g i * f ω := by
  simp only [normalSpace,Submodule.mem_iInf,LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    smul_apply,ContinuousLinearMap.id_apply,sub_eq_zero]
  constructor
  · intro h i
    filter_upwards [a.coe_koopman (t i) f,Lp.coeFn_smul (normalWeight t g i) f] with ω ho hs
    rw [h i] at ho
    exact ho.symm.trans hs
  · intro h i
    apply Lp.ext
    filter_upwards [a.coe_koopman (t i) f,h i,Lp.coeFn_smul (normalWeight t g i) f] with ω ho he hs
    exact ho.trans (he.trans hs.symm)

lemma normalSpace_isClosed (g : E) : IsClosed (normalSpace a t g : Set H) := by
  let c (i : I) := a.koopman (t i) - normalWeight t g i • ContinuousLinearMap.id ℂ H
  have eq : (normalSpace a t g : Set H) = ⋂ i : I, {f | c i f = 0} := by
    ext f
    simp only [normalSpace,Submodule.mem_iInf,SetLike.mem_coe,Set.mem_iInter,Set.mem_ofPred_eq,
      LinearMap.mem_ker,ContinuousLinearMap.coe_coe,c]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_eq (c i).continuous continuous_const

structure FullNormalPhase (g : E) where
  phase : X → ℂ
  measurable : Measurable phase
  bound : ∀ ω, ‖phase ω‖ ≤ 1
  unit_on_support : ∀ ω, phase ω ≠ 0 → ‖phase ω‖ = 1
  eigen : ∀ i, ∀ᵐ ω ∂μ, phase (a.τ (t i) ω) = normalWeight t g i * phase ω
  maximal : ∀ (f : H), f ∈ normalSpace a t g → ∀ᵐ ω ∂μ, phase ω = 0 → f ω = 0

def FullNormalPhase.mass {g : E} (U : FullNormalPhase a t g) : ℝ≥0∞ :=
  μ {ω | U.phase ω ≠ 0}

theorem exists_fullNormalPhase [SeparableSpace H] (g : E) :
    Nonempty (FullNormalPhase a t g) := by
  obtain ⟨u,um,_,ue,us⟩ := NormalPhase.exists_phase_support (normalSpace a t g)
    (fun i => a.τ (t i)) (normalWeight t g)
    (fun i => (a.preserving (t i)).quasiMeasurePreserving) (normalWeight_norm t g)
    (fun f i => (normalSpace_iff a t g f).mp f.2 i)
  let v (ω : X) := NormalPhase.phase (u ω)
  have vn (ω : X) : ‖v ω‖ = if u ω = 0 then 0 else 1 := NormalPhase.phase_norm (u ω)
  have hv : ∀ ω, ‖v ω‖ ≤ 1 := by intro ω; rw [vn]; split <;> norm_num
  have vu : ∀ ω, v ω ≠ 0 → ‖v ω‖ = 1 := by
    intro ω hω
    have hu : u ω ≠ 0 := by
      intro he
      simp [v, NormalPhase.phase,he] at hω
    simp [vn,hu]
  refine ⟨⟨v,NormalPhase.measurable_phase.comp um,hv,vu,?_,?_⟩⟩
  · intro i
    filter_upwards [ue i] with ω hω
    change NormalPhase.phase (u (a.τ (t i) ω)) = normalWeight t g i * NormalPhase.phase (u ω)
    rw [hω,NormalPhase.phase_mul_unit (normalWeight_norm t g i)]
  · intro f hf
    filter_upwards [us ⟨f,hf⟩] with ω hω hzero
    have hh := vn ω
    rw [hzero,norm_zero] at hh
    have he : u ω = 0 := by by_contra hn; simp [hn] at hh
    simpa [he] using hω.symm

theorem FullNormalPhase.mass_add_le [IsProbabilityMeasure μ]
    {g h : E} (U : FullNormalPhase a t g) (V : FullNormalPhase a t h)
    (W : FullNormalPhase a t (g+h)) : U.mass + V.mass ≤ 1 + W.mass := by
  let k (ω : X) := U.phase ω * V.phase ω
  have km : Measurable k := U.measurable.mul V.measurable
  have kl : MemLp k 2 μ := by
    refine (memLp_const (1 : ℝ)).mono' km.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      change ‖U.phase ω * V.phase ω‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul (U.bound ω) (V.bound ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let f := kl.toLp k
  have fk : ⇑f =ᵐ[μ] k := kl.coeFn_toLp
  have eig : f ∈ normalSpace a t (g+h) := by
    apply (normalSpace_iff a t _ f).mpr
    intro i
    filter_upwards [fk,(a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp fk,
      U.eigen i,V.eigen i] with ω hω ht hu hv
    change f (a.τ (t i) ω) = k (a.τ (t i) ω) at ht
    rw [ht,hω,normalWeight_add]
    change U.phase (a.τ (t i) ω) * V.phase (a.τ (t i) ω) =
      _ * (U.phase ω * V.phase ω)
    rw [hu,hv]
    ring
  let A : Set X := {ω | U.phase ω ≠ 0}
  let B : Set X := {ω | V.phase ω ≠ 0}
  let C : Set X := {ω | W.phase ω ≠ 0}
  have sub : μ (A ∩ B) ≤ μ C := by
    apply measure_mono_ae
    filter_upwards [W.maximal f eig,fk] with ω hω hfk
    intro hi hz
    obtain ⟨hu,hv⟩ := hi
    have hk : U.phase ω * V.phase ω = 0 := hfk.symm.trans (hω hz)
    exact (mul_ne_zero hu hv) hk
  have mB : MeasurableSet B := (V.measurable (measurableSet_singleton (0 : ℂ))).compl
  have un : μ (A ∪ B) ≤ 1 := by simpa using measure_mono (subset_univ (A ∪ B)) (μ := μ)
  change μ A + μ B ≤ 1 + μ C
  rw [← measure_union_add_inter A mB]
  exact add_le_add un sub

theorem FullNormalPhase.mass_zero [IsProbabilityMeasure μ]
    (U : FullNormalPhase a t 0) : U.mass = 1 := by
  let f := Lp.const 2 μ (1 : ℂ)
  have hc : ∀ᵐ ω ∂μ, f ω = 1 := Lp.coeFn_const 2 μ _
  have eig : f ∈ normalSpace a t 0 := by
    apply (normalSpace_iff a t 0 f).mpr
    intro i
    filter_upwards [hc,(a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp hc] with ω h₁ h₂
    change f (a.τ (t i) ω) = 1 at h₂
    rw [h₂,h₁]
    simp [normalWeight]
  have h : ∀ᵐ ω ∂μ, U.phase ω ≠ 0 := by
    filter_upwards [U.maximal f eig,hc] with ω hω h₁ hzero
    exact one_ne_zero (h₁.symm.trans (hω hzero))
  apply le_antisymm (by simpa [FullNormalPhase.mass] using measure_mono (subset_univ {ω | U.phase ω ≠ 0}) (μ := μ))
  have sub : (univ : Set X) ≤ᵐ[μ] {ω | U.phase ω ≠ 0} := h.mono (fun _ hx _ => hx)
  simpa [FullNormalPhase.mass] using measure_mono_ae sub

/-- Multiplication by one's maximal unit phase identifies the normal
eigenspace with the supported part of the zero-character invariants.
The scalar probability and action are the original ones. -/
theorem FullNormalPhase.preimage {g : E} (U : FullNormalPhase a t g)
    (f : H) (hf : f ∈ normalSpace a t g) :
    ∃ b : H, b ∈ normalSpace a t 0 ∧
      (∀ᵐ ω ∂μ, b ω = conj (U.phase ω) * f ω) ∧
      (∀ᵐ ω ∂μ, U.phase ω * b ω = f ω) := by
  obtain ⟨C,c⟩ := Band.multiplier (μ := μ)
    (m := fun x => conj (U.phase x)) (Complex.continuous_conj.measurable.comp U.measurable)
    (Eventually.of_forall (fun x => by simpa only [Complex.norm_conj] using U.bound x))
  refine ⟨C f, ?_, c f, ?_⟩
  · apply (normalSpace_iff a t 0 (C f)).mpr
    intro i
    filter_upwards [c f,(a.preserving (t i)).quasiMeasurePreserving.ae_eq_comp (c f),
      U.eigen i,(normalSpace_iff a t g f).mp hf i] with ω hl hr hu he
    change C f (a.τ (t i) ω) = conj (U.phase (a.τ (t i) ω)) * f (a.τ (t i) ω) at hr
    rw [hr,hl,hu,he]
    have hzero : normalWeight t 0 i = 1 := by simp [normalWeight]
    rw [hzero,one_mul]
    rw [map_mul]
    have hunit : conj (normalWeight t g i) * normalWeight t g i = 1 := by
      rw [mul_comm,Complex.mul_conj',normalWeight_norm,Complex.ofReal_one,one_pow]
    calc
      _ = (conj (normalWeight t g i) * normalWeight t g i) *
        (conj (U.phase ω) * f ω) := by ring
      _ = _ := by rw [hunit,one_mul]
  · filter_upwards [c f,U.maximal f hf] with ω hω hsupport
    rw [hω]
    by_cases hz : U.phase ω = 0
    · simp [hz,hsupport hz]
    · rw [← mul_assoc,Complex.mul_conj',U.unit_on_support ω hz,Complex.ofReal_one,one_pow,one_mul]

#print axioms exists_fullNormalPhase
#print axioms FullNormalPhase.mass_add_le
#print axioms FullNormalPhase.mass_zero
#print axioms FullNormalPhase.preimage

end KiwiLean.R403.Transfer.Action
