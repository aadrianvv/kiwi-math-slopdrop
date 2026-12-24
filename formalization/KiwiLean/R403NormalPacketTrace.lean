import KiwiLean.R403PacketSeeds
import KiwiLean.R403TwistedPackets
import KiwiLean.R403InvariantSamples

/-! The concrete joint-normal packets implement the relative trace's
intertwining axioms for every coefficient multiplier. -/

open Filter MeasureTheory SchwartzMap FourierTransform TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace ComplexConjugate
noncomputable section
set_option autoImplicit false

namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E X L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F : Submodule ℂ (Lp ℂ 2 μ)} [CompleteSpace F]
    {a : Action E μ} {v : F} {t : L →L[ℝ] E}

local notation "H" => Lp ℂ 2 μ
local notation "adj" => ContinuousLinearMap.adjoint

namespace PacketData

set_option maxHeartbeats 1600000
abbrev toTracePackets (pp : PacketData a F v t) : KiwiLean.R403.Trace.PacketSystem L (↥F) H :=
  { v := v
    B := pp.b
    D := pp.b'
    continuous_B := pp.continuous_b
    continuous_D := pp.continuous_b'
    dense_B := pp.dense_b
    dense_D := pp.dense_b'
    lengths := pp.lengths
    R := pp.R
    acts := pp.acts
    adjoint_acts := pp.adjoint_acts
    X := pp.twist }

private lemma commute_scalar_const {Q : EndSec L H} {B : H →L[ℂ] H}
    (hQ : Acts Q (fun _ => B)) : Local Q := by
  intro Z φ hZ
  ext f : 1
  change Z (Q f) = Q (Z f)
  apply Lp.ext
  filter_upwards [hQ (Z f), hQ f, hZ (Q f), hZ f] with s h₁ h₂ h₃ h₄
  rw [h₃,h₂,h₁,h₄,map_smul]

set_option maxHeartbeats 1600000 in
theorem coefficient_in_trace_alg (D : PacketData a F v t)
    {Q : EndSec L H} {B : H →L[ℂ] H} (hQ : Acts Q (fun _ => B)) (u : X → ℂ)
    (hu : Measurable u) (bound : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C)
    (hb : ∀ f, ∀ᵐ ω ∂μ, B f ω = u ω * f ω) : Q ∈ (toTracePackets D).alg := by
  obtain ⟨C,hC⟩ := bound
  obtain ⟨B',hb'⟩ := Band.multiplier (μ := μ) (m := fun x => conj (u x))
    (Complex.continuous_conj.measurable.comp hu)
    (hC.mono fun _ h => by simpa only [Complex.norm_conj] using h)
  have he : B.adjoint = B' := by
    ext g : 1
    apply ext_inner_left ℂ
    intro f
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb f,hb' g] with ω hf hg
    rw [hf,hg]
    simp only [RCLike.inner_apply,map_mul,mul_assoc]
    ring
  have hadj : Acts (star Q) (fun _ => B') := by
    rw [ContinuousLinearMap.star_eq_adjoint,← he]
    exact hQ.adjoint_of_const
  apply PacketSystem.mem_iff.mpr
  exact ⟨⟨commute_scalar_const hQ,fun i => D.twist_multiplier u hb hQ i⟩,
    commute_scalar_const hadj,fun i => D.twist_multiplier (fun x => conj (u x)) hb' hadj i⟩

set_option maxHeartbeats 3200000 in
theorem coefficient_intertwines (D : PacketData a F v t)
    {U : F →L[ℂ] H} {A : Sections L F →L[ℂ] Sections L H}
    (hA : Acts A (fun _ => U)) (u : X → ℂ)
    (hu : Measurable u) (bound : ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C)
    (hU : ∀ f, ∀ᵐ ω ∂μ, U f ω = u ω * (f : H) ω) :
    (toTracePackets D).Intertwines A := by
  obtain ⟨C,hC⟩ := bound
  obtain ⟨B,hB⟩ := Band.multiplier hu hC
  obtain ⟨Q,hQ⟩ := Acts.const L B
  obtain ⟨J,hJ⟩ := Acts.const L F.subtypeL
  have nj (f : F) : B (F.subtypeL f) = U f := by
    apply Lp.ext
    filter_upwards [hB (F.subtypeL f),hU f] with ω h₁ h₂
    exact h₁.trans h₂.symm
  have idA : A = Q ∘L J := by
    ext f : 1
    apply Lp.ext
    filter_upwards [hA f,hQ (J f),hJ f] with s h₁ h₂ h₃
    change A f s = Q (J f) s
    rw [h₁,h₂,h₃,nj]
  have hAdj := hA.adjoint_of_const
  refine ⟨?_,?_,?_,fun i g => D.twist_phase_adjoint u U hU hA i g⟩
  · intro Z Y φ hz hy f
    apply Lp.ext
    filter_upwards [hA (Z f),hA f,hz f,hy (A f)] with s h₁ h₂ h₃ h₄
    rw [h₁,h₄,h₂,h₃,map_smul]
  · intro Z Y φ hz hy g
    apply Lp.ext
    filter_upwards [hAdj (Y g),hAdj g,hy g,hz (A.adjoint g)] with s h₁ h₂ h₃ h₄
    rw [h₁,h₄,h₂,h₃,map_smul]
  · intro i f
    rw [idA]
    have h := D.twist_inclusion hJ i f
    have hc := D.twist_multiplier u hB hQ i
    change Q (J (𝓕⁻ (D.R i f))) = D.twist i (Q (J (𝓕⁻ f)))
    rw [h]
    exact congrArg (fun T : EndSec L H => T (J (𝓕⁻ f))) hc.eq.symm

set_option maxHeartbeats 3200000 in
theorem coefficient_seeds [SeparableSpace H]
    (D : PacketData a F v t) (vOne : ∀ᵐ ω ∂μ, (v : H) ω = 1) :
    ∃ (M : ℕ → EndSec L H) (B : ℕ → H →L[ℂ] H) (c : ℕ → ℂ),
      (∀ i, M i ∈ (toTracePackets D).alg) ∧ (∀ i, ‖M i‖ ≤ 1) ∧
      (∀ i, Acts (M i) (fun _ => B i)) ∧ DenseRange (fun i => c i • B i (v : H)) := by
  let S : Submodule ℂ H := ⊤
  have inv (f : H) : f ∈ S ↔ ∀ i : Fin 0, ∀ᵐ ω ∂μ, f (a.τ ((fun _ : Fin 0 => (0:E)) i) ω) = f ω :=
    ⟨fun _ i => Fin.elim0 i,fun _ => Submodule.mem_top⟩
  obtain ⟨b,bd,bB⟩ := Invariant.samples inv
  choose C hC using bB
  let d (i : ℕ) : ℝ := max 1 (C i)
  have dp (i : ℕ) : 0 < d i := (zero_lt_one.trans_le (le_max_left _ _))
  let u (i : ℕ) (ω : X) : ℂ := (b i : H) ω / (d i : ℂ)
  have um (i : ℕ) : Measurable (u i) :=
    (Lp.stronglyMeasurable (b i : H)).measurable.div_const _
  have un (i : ℕ) : ∀ᵐ ω ∂μ, ‖u i ω‖ ≤ 1 := by
    filter_upwards [hC i] with ω hb
    have hc : ‖(b i : H) ω‖ ≤ d i := hb.trans (le_max_right _ _)
    change ‖(b i : H) ω / (d i : ℂ)‖ ≤ 1
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (dp i).le,div_le_iff₀ (dp i),one_mul]
    exact hc
  choose B hB using fun i => Band.multiplier (μ := μ) (um i) (un i)
  choose M hM using fun i => Acts.const L (B i)
  have bNorm (i : ℕ) (f : H) : ‖B i f‖ ≤ ‖f‖ := by
    have h : ‖B i f‖ ≤ (1 : ℝ) * ‖f‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hB i f,un i] with ω hw hn
      rw [hw,norm_mul]
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    simpa only [one_mul] using h
  have mNorm (i : ℕ) : ‖M i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hM i f] with s hs
    rw [hs,one_mul]
    exact bNorm i (f s)
  have same (i : ℕ) : (d i : ℂ) • B i (v : H) = (b i : H) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (d i : ℂ) (B i (v : H)),hB i (v : H),vOne] with ω h₁ h₂ h₃
    rw [h₁,Pi.smul_apply,smul_eq_mul,h₂,h₃,mul_one]
    change (d i : ℂ) * ((b i : H) ω / (d i : ℂ)) = _
    have hn : (d i : ℂ) ≠ 0 := by exact_mod_cast (dp i).ne'
    field_simp
  have denseH : DenseRange (fun i => (b i : H)) :=
    (show Function.Surjective (fun z : S => (z : H)) from fun x => ⟨⟨x,Submodule.mem_top⟩,rfl⟩).denseRange.comp
      bd continuous_subtype_val
  exact ⟨M,B,fun i => (d i : ℂ),
    fun i => D.coefficient_in_trace_alg (hM i) (u i) (um i) ⟨1,un i⟩ (hB i),
    mNorm,hM,by simpa only [same] using denseH⟩

theorem normal_multipliers [SeparableSpace H]
    (D : PacketData a F v t) (vOne : ∀ᵐ ω ∂μ, (v : H) ω = 1) :
    Nonempty ((toTracePackets D).Multipliers F.subtypeL) := by
  obtain ⟨M,B,c,hmem,hnorm,hact,hdense⟩ := D.coefficient_seeds vOne
  refine ⟨{ M := M, m := B, act := hact, norm_le := hnorm, mem := hmem, c := c, dense := ?_ }⟩
  exact hdense

theorem inclusion_intertwines (D : PacketData a F v t)
    {J : Sections L F →L[ℂ] Sections L H} (hJ : Acts J (fun _ => F.subtypeL)) :
    (toTracePackets D).Intertwines J :=
  D.coefficient_intertwines hJ (fun _ => 1) measurable_const
    ⟨1,Eventually.of_forall fun _ => norm_one.le⟩ (fun _ => Eventually.of_forall fun _ => (one_mul _).symm)

#print axioms coefficient_in_trace_alg
#print axioms coefficient_intertwines
#print axioms coefficient_seeds
#print axioms normal_multipliers

end PacketData
end KiwiLean.R403.Transfer.Action
