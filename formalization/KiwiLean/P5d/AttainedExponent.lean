import KiwiLean.P5d.CanonicalExponent
import KiwiLean.P5d.StrictDimension

/-! The fixed-covariance theorem and compact attainment in one statement.
The walk and the continuous-path comparison law live on distinct
probability spaces. No coupling and no quantitative rate is assumed. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
open scoped ENNReal Topology
noncomputable section

variable {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d}

theorem WalkIID.attained_exponent (h : WalkIID X (P : Measure Ω))
    (hd : 2 ≤ d) (hs : S.PosDef) (he : stepCovariance X (P : Measure Ω) = S) :
    Tendsto (fun n : ℕ ↦ log (expectedStrict P X n) / log n) atTop (𝓝 (exponent S)) ∧
    Tendsto (fun n : ℕ ↦ log (expectedWeak P X n) / log n) atTop (𝓝 (exponent S)) ∧
    (∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ ↦ log (strictLis n (X ω)) / log n) atTop (𝓝 (exponent S)) ∧
      Tendsto (fun n : ℕ ↦ log (weakLis n (X ω)) / log n) atTop (𝓝 (exponent S))) ∧
    ∀ᵐ f : WalkPath d ∂(wiener S : Measure (WalkPath d)),
      ∃ T : Set (↥unitInterval), IsCompact T ∧ T.Nonempty ∧
        (∀ r : Fin d, StrictMonoOn (fun t ↦ f t r) T) ∧
        dimH T = ENNReal.ofReal (exponent S) ∧
        IsGreatest {v | ∃ E : Set (↥unitInterval),
          (∀ r : Fin d, StrictMonoOn (fun t ↦ f t r) E) ∧ dimH E = v} (dimH T) ∧
        IsGreatest {v | ∃ E : Set (↥unitInterval), MonotoneOn f E ∧ dimH E = v} (dimH T) := by
  obtain ⟨hl,hu,ha⟩ := h.common_exponent hd hs he
  refine ⟨hl,hu,ha,?_⟩
  have hb := h.wiener_mesh hs.posSemidef he
  filter_upwards [h.restriction_dimension hb (h.full_of_posDef hs he) hd] with f hf
  obtain ⟨hupper,T,hc,hn,ht,hm,hdim⟩ := hf
  have hstrict (r : Fin d) : StrictMonoOn (fun t ↦ f t r) T :=
    fun x hx y hy hxy ↦ ht x hx y hy hxy r
  refine ⟨T,hc,hn,hstrict,hdim,⟨⟨T,hstrict,rfl⟩,?_⟩,⟨⟨T,hm,rfl⟩,?_⟩⟩
  · rintro _ ⟨E,hE,rfl⟩
    refine (hupper E ?_).trans_eq hdim.symm
    intro x hx y hy hxy r
    exact (hE r).monotoneOn hx hy hxy
  · rintro _ ⟨E,hE,rfl⟩
    exact (hupper E hE).trans_eq hdim.symm

#print axioms WalkIID.attained_exponent
end
end KiwiLean.P5d
