import KiwiLean.R403Multiplier
import KiwiLean.R403CovariantPlanes

/-!
# R403: reducing §4 covariance to the dynamical operators

No commutation with a spectral projection, comparison, or polar field is
assumed. It suffices to have the phase maps and the twisted multiplication
operators intertwining the underlying translations and B_y in (1).
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform SchwartzMap
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

local notation "adj" => ContinuousLinearMap.adjoint

namespace Slab

open Trace

variable {E L ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {M B T : E → H →L[ℂ] H}
    {S : Slab E L ι}

/-- The algebraic action on bounded invariant functions, expressed by
the packet, translation and multiplication identities that remain to
be obtained from the probability-space model. -/
structure TranslationPlane (S : Slab E L ι) (P : Set E → H →L[ℂ] H)
    (B T : E → H →L[ℂ] H) (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] where
  j : F →L[ℂ] H
  u : F →L[ℂ] H
  v : F
  unit : ‖v‖ = 1
  isometry : ∀ x, ‖j x‖ = ‖x‖
  atom : P {0} (j v) = j v
  invariant : j ∘L adj j = P (S.level 0)
  phase : u ∘L adj u = P (S.level S.width)
  b : ℕ → L → F
  b' : ℕ → L → F
  continuous_b : ∀ i, Continuous (b i)
  continuous_b' : ∀ i, Continuous (b' i)
  dense_b : DenseRange (fun i ↦ b i 0)
  dense_b' : ∀ x, DenseRange (fun i ↦ b' i x)
  lengths : ∀ i x, ‖b' i x‖ = ‖b i 0‖
  R : ℕ → EndSec L F
  acts : ∀ i (φ : 𝓢(L, ℂ)), ∀ᵐ x, R i (packet φ v) x = φ x • b i x
  adjoint_acts : ∀ i (ψ : 𝓢(L, ℂ)), ∀ᵐ x, star (R i) (packet ψ v) x = ψ x • b' i x
  X : ℕ → EndSec L H
  translation : ∀ i y Y, Acts Y (twistedTranslation S.tangent T y) →
    Commute (X i) Y ∧ Commute (star (X i)) Y
  multiplier : ∀ i y (Z : EndSec L H), Acts Z (fun _ ↦ B y) → Commute (X i) Z
  inclusion : ∀ J : Sections L F →L[ℂ] Sections L H, Acts J (fun _ ↦ j) →
    ∀ i (f : Sections L F), J (𝓕⁻ (R i f)) = X i (J (𝓕⁻ f))
  phase_adjoint : ∀ U : Sections L F →L[ℂ] Sections L H, Acts U (fun _ ↦ u) →
    ∀ i (g : Sections L H), 𝓕 (adj U (X i g)) = R i (𝓕 (adj U g))

variable [Finite ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [SeparableSpace H] {ρ : Measure E} [ρ.IsAddHaarMeasure]

namespace TranslationPlane

variable (R : TranslationPlane S P B T F)

omit [Finite ι] [SeparableSpace H] [CompleteSpace H] [FiniteDimensional ℝ E] [BorelSpace E] [ρ.IsAddHaarMeasure] in
lemma lifted_translations (h : StationaryFormula ρ M B T) (t : L →L[ℝ] E) (y : E) :
    ∃ Y : EndSec L H, Acts Y (twistedTranslation t T y) := by
  apply Acts.lift (c := 1)
  · intro f
    have hc : Continuous (fun s ↦ wave (t s) y) := by unfold wave; fun_prop
    exact hc.aestronglyMeasurable.smul
      ((T y).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
  · refine Eventually.of_forall fun s x ↦ ?_
    change ‖wave (t s) y • T y x‖ ≤ _
    rw [norm_smul, StationaryFormula.norm_wave, h.isometry]

/-- From twisted translations to the full input for the global exchange. -/
def toCovariant (hP : Spectral P) (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (ht : HasMoments P T) (h : StationaryFormula ρ M B T) (K : Set E) :
    CovariantPlane S K P M F where
  j := R.j
  u := R.u
  v := R.v
  unit := R.unit
  isometry := R.isometry
  atom := R.atom
  invariant := R.invariant
  phase := R.phase
  twists := by
    intro C A D N J U hC hA hD hN hJ hU
    choose Y hy using lifted_translations h S.tangent
    choose Z hz using fun y ↦ Acts.const L (B y)
    refine ⟨{
      B := R.b
      B' := R.b'
      continuous_B := R.continuous_b
      continuous_B' := R.continuous_b'
      dense_B := R.dense_b
      dense_B' := R.dense_b'
      lengths := R.lengths
      R := R.R
      acts := R.acts
      adjoint_acts := R.adjoint_acts
      X := R.X
      inclusion := R.inclusion J hJ
      phase := R.phase_adjoint U hU
      central := ?_ }⟩
    intro i
    have hxy (y : E) := (R.translation i y _ (hy y)).1
    have hxy' (y : E) := (R.translation i y _ (hy y)).2
    have hface (b : ℝ) (s : L) :
        S.face s b = frequencyShift S.tangent (S.face 0 b) s := by
      ext θ
      change S.height θ = b ∧ S.clear (S.tangent s + θ) ↔
        S.height (S.tangent s + θ) = b ∧ S.clear (S.tangent 0 + (S.tangent s + θ))
      rw [map_add, S.parallel, map_zero, zero_add, zero_add]
    have hcenter (s : L) :
        cutoff K (S.base s) = frequencyShift S.tangent (cutoff K S.p) s := by
      ext θ
      change S.p + S.tangent s + θ ∈ interior K ↔ S.p + (S.tangent s + θ) ∈ interior K
      rw [add_assoc]
    have hf (b : ℝ) : (fun s ↦ P (S.face s b)) =
        (fun s ↦ P (frequencyShift S.tangent (S.face 0 b) s)) :=
      funext fun s ↦ congrArg P (hface b s)
    rw [hf] at hA hD
    simp_rw [hcenter] at hC
    exact ⟨commute_shifted hP hself ht S.tangent (measurable_cutoff K _) hC hy hxy hxy',
      commute_shifted hP hself ht S.tangent (S.measurable_face 0 0) hA hy hxy hxy',
      commute_shifted hP hself ht S.tangent (S.measurable_face 0 _) hD hy hxy hxy',
      h.commute_plane S.p S.tangent hN hy hz hxy (fun y ↦ R.multiplier i y _ (hz y))⟩

#print axioms toCovariant
end TranslationPlane
end Slab

universe w

variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H]
    {F : (E →L[ℝ] ℝ) → Type*} [∀ f, NormedAddCommGroup (F f)]
    [∀ f, InnerProductSpace ℂ (F f)] [∀ f, CompleteSpace (F f)]
    {P : Set E → H →L[ℂ] H} {M B T : E → H →L[ℂ] H} {γ : ℝ}
    {ρ : Measure E} [ρ.IsAddHaarMeasure]

/-- All oriented supporting sections balance under the stationary
comparison, joint spectral moments, formula (1) and the dynamical
translation/phase data. No spectral commutation is assumed. -/
theorem balanced_sections_of_translations
    (ν : Measure E) [ν.IsAddHaarMeasure]
    (hK : Convex ℝ K) (hc : IsCompact K) (ho : (interior K).Nonempty)
    (hP : Spectral P) (hself : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (hatom : ∃ v, v ≠ 0 ∧ P {0} v = v)
    (hM : Continuous M) (hproj : ∀ z, IsStarProjection (M z))
    (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂ν, ‖P (cutoff K z) - M z‖ ≤ γ)
    (ht : HasMoments P T) (h : StationaryFormula ρ M B T)
    (hsys : ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ {ι : Type w} [Finite ι] (S : Slab E f.ker ι),
      S.ClosedDescription K → S.tangent = f.ker.subtypeL → (S.height = f ∨ S.height = -f) →
      Nonempty (S.TranslationPlane P B T (F f))) :
    ∀ (f : E →L[ℝ] ℝ), f ≠ 0 → ∀ p ∈ K, ∀ q ∈ K, (∀ x ∈ K, f p ≤ f x) →
      (∀ x ∈ K, f x ≤ f q) → ∀ (μ : Measure f.ker), ∀ [μ.IsAddHaarMeasure],
      μ {v : f.ker | p + v ∈ K} = μ {v : f.ker | q + v ∈ K} := by
  refine balanced_sections_of_covariance (F := F) ν hK hc ho hP hself hatom hM hproj hγ hlt hcmp ?_
  intro f hf ι hi S hs ht' hh
  obtain ⟨R⟩ := hsys f hf S hs ht' hh
  exact ⟨R.toCovariant hP hself ht h K⟩

#print axioms balanced_sections_of_translations

end KiwiLean.R403
