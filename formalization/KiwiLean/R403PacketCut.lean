import KiwiLean.R403PacketTrace
import KiwiLean.R403SpectralLifts

/-!
# R403 Part II: vacuum columns of bounded spectral cuts

Applying a bounded cut to a phase intertwiner produces a reciprocal
column as soon as the vacuum column has finite L² mass. The relative
projection trace is then exactly that mass.
-/

open Filter MeasureTheory SchwartzMap FourierTransform Set Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace.PacketSystem

local notation "adj" => ContinuousLinearMap.adjoint

variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {W : PacketSystem L F H} {A : Sections L F →L[ℂ] Sections L H}
    {U : F →L[ℂ] H} {K : EndSec L H} {k : L → H →L[ℂ] H}

lemma Intertwines.cut (hint : W.Intertwines A) (ha : Acts A (fun _ ↦ U))
    (hk : K ∈ W.alg) (hact : Acts K k) (hm : MemLp (fun s ↦ k s (U W.v)) 2) :
    W.Pair (K ∘L A) (hm.toLp _) := by
  refine ⟨hint.left hk, ?_⟩
  intro φ
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [hact (A (𝓕⁻ (packet φ W.v))), ha (𝓕⁻ (packet φ W.v)),
    packet_inv_ae φ W.v, hm.coeFn_toLp] with s h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, map_smul]

lemma factorization (ha : Acts A (fun _ ↦ U)) (hact : Acts K k)
    (hp : IsStarProjection K) (hr : ∀ s x, U (adj U (k s x)) = k s x) :
    K = (K ∘L A) ∘L adj (K ∘L A) := by
  have he (f : Sections L H) : A (adj A (K f)) = K f := by
    apply Lp.ext
    filter_upwards [ha (adj A (K f)), ha.adjoint_of_const (K f), hact f] with s h₁ h₂ h₃
    simp only [h₁,h₂,h₃,hr]
  rw [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint K,
    hp.isSelfAdjoint.star_eq]
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, he]
  rw [← mul_apply_eq_comp, hp.isIdempotentElem.eq]

/-- Trace normalization on any bounded cut in the range of a phase map.
A Haar-slice computation of the integral can now be used directly. -/
theorem mass_of_cut (s : W.system.Seeds) (hint : W.Intertwines A)
    (ha : Acts A (fun _ ↦ U)) (hk : K ∈ W.alg) (hact : Acts K k)
    (hp : IsStarProjection K) (hr : ∀ t x, U (adj U (k t x)) = k t x)
    (hm : AEStronglyMeasurable (fun t ↦ k t (U W.v)))
    (hf : ∫⁻ t, ENNReal.ofReal (‖k t (U W.v)‖ ^ 2) < ∞) :
    K ∈ s.frame.ideal.fin ∧ ENNReal.ofReal (s.frame.ideal.tr K) =
      ∫⁻ t, ENNReal.ofReal (‖k t (U W.v)‖ ^ 2) := by
  have hv := memLp_energy hm hf
  obtain ⟨h₁,h₂⟩ := s.normalization (hint.cut ha hk hact hv) hp (factorization ha hact hp hr)
  exact ⟨h₁, by rw [h₂, energy_eq hv]⟩

/-- The version with a real trace, retaining nonnegativity. -/
theorem real_mass_of_cut (s : W.system.Seeds) (hint : W.Intertwines A)
    (ha : Acts A (fun _ ↦ U)) (hk : K ∈ W.alg) (hact : Acts K k)
    (hp : IsStarProjection K) (hr : ∀ t x, U (adj U (k t x)) = k t x)
    (hm : AEStronglyMeasurable (fun t ↦ k t (U W.v)))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hf : ∫⁻ t, ENNReal.ofReal (‖k t (U W.v)‖ ^ 2) = ENNReal.ofReal r) :
    K ∈ s.frame.ideal.fin ∧ s.frame.ideal.tr K = r := by
  have hv := memLp_energy hm (hf.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨h₁,h₂⟩ := s.normalization (hint.cut ha hk hact hv) hp (factorization ha hact hp hr)
  refine ⟨h₁, ?_⟩
  rw [h₂]
  rw [energy_eq hv] at hf
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) hr0).mp hf

#print axioms mass_of_cut
#print axioms real_mass_of_cut

end KiwiLean.R403.Trace.PacketSystem
