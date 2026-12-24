import KiwiLean.R403LineSeeds
import KiwiLean.R403NormalBandProjection

/-! # Factoring a single-character band as a column times its adjoint

The ambient action has two independent normal directions. On the
single-line invariant packet system, a bounded tangential band is in
the algebra by subgroup restriction. The factorization only asserts
finiteness in the single-line system, never for the full relative
trace.
-/

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Transfer.Action.PacketData

open Trace

variable {E L X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [MeasurableSpace L] [BorelSpace L]
    [FiniteDimensional ℝ L] [MeasurableSpace X] {μ : Measure X}
    {a : Action E μ} {n : ℝ →L[ℝ] E} {t : L →L[ℝ] E}
    {P : Set E → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

local notation "H" => Lp ℂ 2 μ
local notation "F" => normalSpace a (n : ℝ → E) 0

set_option maxHeartbeats 2400000 in
theorem line_band_mem [SeparableSpace H]
    {v : F} (D : PacketData a F v ((2 * π) • t))
    (hi : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (hz : ∀ s x, inner ℝ (n s) (t x) = 0)
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    {g : ℝ} {B : Set L} (hb : MeasurableSet B) {Q : EndSec L H}
    (ha : Acts Q (fun x => P (translatedBand n.adjoint t.adjoint g B x))) :
    Q ∈ D.toTracePackets.alg := by
  obtain ⟨Y,hY,_,hy⟩ := D.normal_cut hz hp ht g
  obtain ⟨Z,hZ,_,hz'⟩ := D.tangential_cut hi hp ht hb
  have he : Y * Z = Q := by
    ext1 f
    rw [mul_apply_eq_comp]
    apply Lp.ext
    filter_upwards [hY (Z f),hZ f,ha f] with s h₁ h₂ h₃
    have hm : MeasurableSet {θ | n.adjoint θ = g} :=
      (isClosed_eq n.adjoint.continuous continuous_const).measurableSet
    have hs : MeasurableSet {θ | s + t.adjoint θ ∈ B} :=
      (measurable_const.add t.adjoint.continuous.measurable) hb
    rw [h₁,h₂,h₃,(ht.spectral hp).inter hm hs]
    rfl
  exact he ▸ D.toTracePackets.alg.mul_mem hy hz'

private theorem norm_le_one_of_factor
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {A : U →L[ℂ] V} {Q : V →L[ℂ] V} (hq : IsStarProjection Q)
    (hf : Q = A ∘L A.adjoint) : ‖A‖ ≤ 1 := by
  have hnorm := ContinuousLinearMap.norm_adjoint_comp_self A.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint,← hf,LinearIsometryEquiv.norm_map] at hnorm
  nlinarith only [operator_norm_le_one hq,hnorm]

private theorem pair_of_cut
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {W : PacketSystem L U V} {J : Sections L U →L[ℂ] Sections L V}
    {u : U →L[ℂ] V} {Q : EndSec L V} {k : L → V →L[ℂ] V}
    (hi : W.Intertwines J) (hJ : Acts J (fun _ => u))
    (hk : Q ∈ W.alg) (ha : Acts Q k) (hq : IsStarProjection Q)
    (hr : ∀ t x, u (u.adjoint (k t x)) = k t x)
    (hv : MemLp (fun x => k x (u W.v)) 2) :
    ∃ (A : Sections L U →L[ℂ] Sections L V) (b : Sections L V),
      W.system.pair A b ∧ ‖A‖ ≤ 1 ∧ Q = A ∘L A.adjoint := by
  have hf := PacketSystem.factorization hJ ha hq hr
  exact ⟨Q ∘L J,hv.toLp _,hi.cut hJ hk ha hv,norm_le_one_of_factor hq hf,hf⟩

set_option maxHeartbeats 2300000 in
theorem line_band_pair [SeparableSpace H]
    {v : F} (D : PacketData a F v ((2 * π) • t))
    (hi : ∀ x y, inner ℝ (t x) (t y) = inner ℝ x y)
    (hn : ∀ x y, inner ℝ (n x) (n y) = inner ℝ x y)
    (hz : ∀ s x, inner ℝ (n s) (t x) = 0)
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P a.koopman)
    {g : ℝ} {B : Set L} (hb : IsCompact B) {Q : EndSec L H}
    (ha : Acts Q (fun x => P (translatedBand n.adjoint t.adjoint g B x)))
    (hq : IsStarProjection Q) :
    ∃ (A : Sections L F →L[ℂ] Sections L H) (u : Sections L H),
      D.toTracePackets.system.pair A u ∧ ‖A‖ ≤ 1 ∧ Q = A ∘L A.adjoint := by
  have hP := ht.spectral hp
  have hmem := D.line_band_mem hi hz hp ht hb.measurableSet ha
  obtain ⟨U⟩ := exists_fullNormalPhase a (n : ℝ → E) (n g)
  obtain ⟨_,V,hV,eV⟩ := FullNormalPhase.into_normal_level hn U hP hp ht
  obtain ⟨J,hJ⟩ := Acts.const L V
  have hint := D.coefficient_intertwines hJ U.phase U.measurable
    ⟨1, Eventually.of_forall U.bound⟩ hV
  let K := translatedBand n.adjoint t.adjoint g B
  have hm : MeasurableSet {w : L × E | w.2 ∈ K w.1} := by
    refine ((isClosed_eq (n.adjoint.continuous.comp continuous_snd)
      continuous_const).measurableSet).inter ?_
    exact (measurable_fst.add (t.adjoint.continuous.measurable.comp measurable_snd)) hb.measurableSet
  have hcol : AEStronglyMeasurable (fun x => P (K x) (V v)) (volume : Measure L) :=
    (hP.measurable_column (fun _ h => (hp _ h).isSelfAdjoint)
      (B := K) hm (V v)).aestronglyMeasurable
  have hr : ∀ x y, V (V.adjoint (P (K x) y)) = P (K x) y := by
    intro x y
    change (V ∘L V.adjoint) (P (K x) y) = P (K x) y
    have hme : MeasurableSet {θ | n.adjoint θ = g} :=
      (isClosed_eq n.adjoint.continuous continuous_const).measurableSet
    have hsub : K x ⊆ {θ | n.adjoint θ = g} := fun θ h => h.1
    have hK : MeasurableSet (K x) := measurableSet_translatedBand _ _ _ hb.measurableSet x
    rw [eV,hP.inter hme hK,inter_eq_self_of_subset_right hsub]
  have hv := memLp_energy hcol
    ((spectral_translated_band_energy hP volume n.adjoint t.adjoint g hb.measurableSet (V v)).trans_lt
      (ENNReal.mul_lt_top hb.measure_lt_top ENNReal.ofReal_lt_top))
  exact pair_of_cut hint hJ hmem ha hq hr hv

end KiwiLean.R403.Transfer.Action.PacketData
