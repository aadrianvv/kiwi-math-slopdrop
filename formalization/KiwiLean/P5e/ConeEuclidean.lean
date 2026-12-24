import KiwiLean.P5e.ConeKilled
import KiwiLean.P5e.ConeNormalCap

/-! Conditional d-dimensional compact reserve and uniform insertion
geometry. The hypotheses on λ and on the survival asymptotic are
the precise analytic inputs, not consequences of this theorem. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory ProbabilityTheory Set Real Module Filter KiwiLean.P5e.Squash
noncomputable section

def spectralDegree (d : ℕ) (lam : ℝ) := √(lam+((d:ℝ)/2-1)^2)-((d:ℝ)/2-1)

theorem spectral_range {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hl : 0 < lam)
    (hu : lam ≤ (d:ℝ)-1) : 0 < spectralDegree d lam ∧ spectralDegree d lam ≤ 1 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  let a := (d:ℝ)/2-1
  have ha : 0 ≤ a := by unfold a; linarith
  have h₁ : a < √(lam+a^2) := by
    exact (Real.sqrt_sq ha).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
  have h₂ : √(lam+a^2) ≤ a+1 := by
    refine (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    unfold a
    linarith only [hu]
  exact ⟨sub_pos.mpr h₁,by change √(lam+a^2)-a ≤ 1; linarith only [h₂]⟩

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    {K : Set (EuclideanSpace ℝ (Fin d))} {S : ℝ → Set Ω}

theorem DeterministicLaw.euclidean
    (h : DeterministicLaw P (stdGaussian (EuclideanSpace ℝ (Fin d))) B v K S)
    (hk : Pointed K) (hd : 2 ≤ d) (hv : v ∈ interior K) (hn : v ≠ 0)
    {lam a : ℝ} (hl : 0 < lam) (hu : lam ≤ (d:ℝ)-1) (ha : 0 < a)
    (hexit : Tendsto (fun t ↦ t^(spectralDegree d lam/2)*P.real (S t)) atTop (nhds a))
    (C₀ : ℝ) (hC : 0 ≤ C₀) :
    Nonempty (Corridor K v (spectralDegree d lam) C₀ (killed P B v S)) := by
  obtain ⟨hp,hp'⟩ := spectral_range hd hl hu
  obtain ⟨A,hA,hA'⟩ := last_density (Fin d)
  have hs : Antitone (fun t ↦ P.real (S t)) := fun _ _ ht ↦ measureReal_mono (h.nested ht)
  have he := exitPower_of_asymptotic hp ha hs
    (fun t _ ↦ (measureReal_mono (Set.subset_univ (S t))).trans_eq probReal_univ) hexit
  refine h.corridor hk (by simpa using hd) hv hn IsGaussian.integrable_id
    integral_id_stdGaussian ?_ hA hA' hp (by linarith only [hp']) he C₀ hC
  exact (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
    IsGaussian.memLp_two_id

#print axioms DeterministicLaw.euclidean
end
end KiwiLean.P5e.Cone
