import KiwiLean.R403NormalPacketTrace
import KiwiLean.R403NormalBandProjection
import KiwiLean.R403PacketCut
import KiwiLean.R403SpectralRules

/-! # The trace of a normal phase band

The observable multiplier is lifted from the invariant subspace. Its
range projection is the spectral level, and the band vacuum energy
computes its trace on the same packet frame as the ambient algebra.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action

open Trace

variable {E G L X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [FiniteDimensional ℝ G]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [FiniteDimensional ℝ L] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

local notation "H" => Lp ℂ 2 μ

variable {a : Action E μ} {n : G →L[ℝ] E} {g : G}

local notation "F" => normalSpace a (n : G → E) 0

set_option maxHeartbeats 3200000 in
theorem FullNormalPhase.band_trace [SeparableSpace H] [CompleteSpace F] {v : F} {u : L →L[ℝ] E}
    (D : PacketData a F v u) (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    (s : D.toTracePackets.system.Seeds) (iso : ∀ x y, inner ℝ (n x) (n y) = inner ℝ x y)
    (U : FullNormalPhase a (n : G → E) (n g))
    {P : Set E → H →L[ℂ] H} (hp : ∀ B, MeasurableSet B → IsStarProjection (P B))
    (ht : HasMoments P a.koopman) (l : E →L[ℝ] L) {B : Set L} (hb : MeasurableSet B)
    (hf : volume B ≠ ∞) {R : EndSec L H}
    (ha : Acts R (fun x => P (translatedBand n.adjoint l g B x)))
    (hrp : IsStarProjection R) (hrm : R ∈ D.toTracePackets.alg) :
    R ∈ s.frame.ideal.fin ∧ s.frame.ideal.tr R = volume.real B * U.mass.toReal := by
  have hP := ht.spectral hp
  have hself := fun A h => (hp A h).isSelfAdjoint
  obtain ⟨_,V,hV,eV⟩ := FullNormalPhase.into_normal_level iso U hP hp ht
  obtain ⟨A,hA⟩ := Acts.const L V
  have hi := D.coefficient_intertwines hA U.phase U.measurable
    ⟨1, Eventually.of_forall U.bound⟩ hV
  let K := translatedBand n.adjoint l g B
  have hm : MeasurableSet {w : L × E | w.2 ∈ K w.1} := by
    refine ((isClosed_eq (n.adjoint.continuous.comp continuous_snd)
      continuous_const).measurableSet).inter ?_
    exact (measurable_fst.add (l.continuous.measurable.comp measurable_snd)) hb
  have hcol : AEStronglyMeasurable (fun x => P (K x) (V v)) (volume : Measure L) :=
    (Spectral.measurable_column (L := L) (P := P) hP hself
      (B := K) hm (V v)).aestronglyMeasurable
  have hr : ∀ x y, V (V.adjoint (P (K x) y)) = P (K x) y := by
    intro x y
    change (V ∘L V.adjoint) (P (K x) y) = P (K x) y
    have hme : MeasurableSet {θ | n.adjoint θ = g} :=
      (isClosed_eq n.adjoint.continuous continuous_const).measurableSet
    have hsub : K x ⊆ {θ | n.adjoint θ = g} := fun θ h => h.1
    have hK : MeasurableSet (K x) := measurableSet_translatedBand _ _ _ hb x
    rw [eV,hP.inter hme hK,inter_eq_self_of_subset_right hsub]
  obtain ⟨x,hx,he⟩ := FullNormalPhase.band_energy iso U hP hself ht volume l hb
  have heq : x = V v := by
    apply Lp.ext
    filter_upwards [hx,hV v,hv] with ω h₁ h₂ h₃
    rw [h₁,h₂,h₃,mul_one]
  rw [heq] at he
  have hu : U.mass ≠ ∞ := measure_ne_top _ _
  refine Trace.PacketSystem.real_mass_of_cut s hi hA hrm ha hrp hr hcol
    (mul_nonneg measureReal_nonneg ENNReal.toReal_nonneg) ?_
  rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf,ENNReal.ofReal_toReal hu]
  exact he

end KiwiLean.R403.Transfer.Action
