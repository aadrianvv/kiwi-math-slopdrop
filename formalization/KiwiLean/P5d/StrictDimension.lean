import KiwiLean.P5d.ManyTrials
import KiwiLean.P5d.GainAssembly
import KiwiLean.P5d.FrameTree
import KiwiLean.P5d.HausdorffUpper

/-! Maximum dimension for strict and weak increasing restrictions.
The exceptional null set does not depend on the monotonicity set.
The lower bound uses the whole-cell gap events and simultaneous
independent trials, not independence from an optimizing chain. -/
namespace KiwiLean.P5d
open MeasureTheory ProbabilityTheory Filter Real _root_.KiwiLean.P5d.Tree
open scoped ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

private theorem trial_supply (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    ∃ (K : ℕ → ℕ) (G : ℕ → Set (WalkPath d)), (∀ i, 0 < K i) ∧ Growth K (gamma B) ∧
      ∀ᶠ i in atTop, MeasurableSet (G i) ∧ 1/16 ≤ (B : Measure (WalkPath d)).real (G i) ∧
        ∀ g ∈ G i, Good g (2^(scale i)) (K i) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (scale_top.eventually (h.gain_with_noise hB hf hd))
  have hs (i : ℕ) : ∃ (K : ℕ) (G : Set (WalkPath d)), 0 < K ∧ (M ≤ i →
      a B (scale i) ≤ 33*(scale i:ℝ)^14*K ∧ MeasurableSet G ∧
      1/16 ≤ (B : Measure (WalkPath d)).real G ∧ ∀ g ∈ G, Good g (2^(scale i)) K) := by
    by_cases hi : M ≤ i
    · obtain ⟨m,K,u,hm,hK,hu,hv,hg,ha,he⟩ := hM i hi
      have hmarg : margin (m+1) ≤ u := by
        have hp : 0 < scale i := by
          by_contra! hz
          rw [he,Gain.noise,Nat.eq_zero_of_le_zero hz] at hu
          norm_num at hu
        have hp' : (1:ℝ) ≤ scale i := by exact_mod_cast hp
        rw [he,Gain.noise,margin,← one_div]
        exact div_le_div_of_nonneg_right (by linarith only [hp']) (by positivity)
      have hh : 1/16 < gapSurplus B m K u :=
        (le_add_of_nonneg_right (by positivity)).trans_lt hg
      refine ⟨K,trial m K u,hK,fun _ ↦ ⟨ha,trial_measurable _ _ _,
        trial_mass h hB hm hu hv hh,?_⟩⟩
      rw [← hm]
      exact fun _ h' ↦ trial_good (by omega) hu hmarg h'
    · exact ⟨1,∅,one_pos,fun hh ↦ (hi hh).elim⟩
  choose K G hK hg using hs
  refine ⟨K,G,hK,growth_of_gain ?_,?_⟩
  · filter_upwards [eventually_ge_atTop M] with i hi
    exact ⟨hK i,(hg i hi).1⟩
  · filter_upwards [eventually_ge_atTop M] with i hi
    exact (hg i hi).2

theorem WalkIID.ae_splits (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    ∀ᵐ f : WalkPath d ∂(B : Measure (WalkPath d)), ∃ K : ℕ → ℕ, (∀ i, 0 < K i) ∧ Growth K (gamma B) ∧
      ∀ᶠ i in atTop, Split f (mesh i) (stages i) (K i) := by
  obtain ⟨K,G,hK,hg,hG⟩ := trial_supply h hB hf hd
  have hp (i : ℕ) := Nat.mul_pos (mesh_pos i) (trials_pos i)
  let E (i : ℕ) := ⋃ b, failed (hp i) (G i) b
  have hh : ∀ᶠ i in atTop,
      (B : Measure (WalkPath d)).real (E i) ≤ (mesh i:ℝ)*(15/16:ℝ)^(trials i) := by
    filter_upwards [hG] with i hi
    exact failures_bound hB (hp i) hi.1 hi.2.1
  filter_upwards [ae_amplify hh] with f hf'
  refine ⟨K,hK,hg,?_⟩
  filter_upwards [hf',hG] with i hi hi'
  exact split_of_success (hp i) hi'.2.2 hi

theorem WalkIID.ae_strict_compact (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    ∀ᵐ f : WalkPath d ∂(B : Measure (WalkPath d)), ∃ S : Set (↥unitInterval), IsCompact S ∧ S.Nonempty ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → StrictStep (f x) (f y)) ∧ ENNReal.ofReal (gamma B) ≤ dimH S := by
  filter_upwards [h.ae_splits hB hf hd] with f hs
  obtain ⟨K,hK,hg,hs⟩ := hs
  exact compact_of_splits hK hg hs

theorem WalkIID.restriction_dimension (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B)
    (hf : FullCovariance X (P : Measure Ω)) (hd : 2 ≤ d) :
    ∀ᵐ f : WalkPath d ∂(B : Measure (WalkPath d)),
      (∀ S : Set (↥unitInterval), MonotoneOn f S → dimH S ≤ ENNReal.ofReal (gamma B)) ∧
      ∃ S : Set (↥unitInterval), IsCompact S ∧ S.Nonempty ∧
        (∀ x ∈ S, ∀ y ∈ S, x < y → StrictStep (f x) (f y)) ∧
        MonotoneOn f S ∧ dimH S = ENNReal.ofReal (gamma B) := by
  filter_upwards [hB.ae_dimH_upper,h.ae_strict_compact hB hf hd] with f hu hl
  obtain ⟨S,hc,hs,ht,hr⟩ := hl
  have hm : MonotoneOn f S := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hle
    · exact le_rfl
    · exact fun r ↦ (ht x hx y hy hle r).le
  exact ⟨hu,S,hc,hs,ht,hm,(hu S hm).antisymm hr⟩

#print axioms WalkIID.restriction_dimension
end
end KiwiLean.P5d
