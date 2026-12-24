import KiwiLean.P5e.RestartDStandard

/-! The exact finite path-event interface between regenerative growth
and the cone-ordered certificates. The events need no chosen maximizer. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory KiwiLean.P5d KiwiLean.P5e.RestartD
open scoped NNReal
noncomputable section

variable {d : ℕ}

def AnchoredWitness (K : Set (VectorD d)) (v : VectorD d)
    (x : ℝ≥0 → VectorD d) (T : ℝ) (n : ℕ) : Prop :=
  ∃ t : ℕ → ℝ≥0, (∀ i ≤ n, (t i:ℝ) ≤ T) ∧ (∀ i < n, t i ≤ t (i+1)) ∧
    ∀ i < n, x (t (i+1)) - x (t i) - v ∈ K

def GrowthWitness (K : Set (VectorD d)) (v : VectorD d)
    (B : ProbabilityMeasure (WalkPath d)) (p ε : ℝ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ j : ℕ, let k := (3:ℕ)^j;
    1/16 ≤ (Law B).real { x | ∃ n : ℕ, (k:ℝ)^(1+ε)/8 ≤ n ∧
      AnchoredWitness K v x (A*(k:ℝ)^(2/p)) n}

theorem growth_of_euclidean {K : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin d)} {p ε : ℝ}
    (h : ∃ A : ℝ, 1 ≤ A ∧ ∀ j : ℕ, let k := (3:ℕ)^j;
      1/16 ≤ (Law (standard d)).real { x | ∃ n : ℕ, (k:ℝ)^(1+ε)/8 ≤ n ∧
        ∃ t : ℕ → ℝ≥0, (∀ i ≤ n, (t i:ℝ) ≤ A*(k:ℝ)^(2/p)) ∧
          (∀ i < n, t i ≤ t (i+1)) ∧
          ∀ i < n, toEuclidean d (x (t (i+1)) - x (t i)) - v ∈ K}) :
    GrowthWitness ((toEuclidean d) ⁻¹' K) ((EuclideanSpace.equiv (Fin d) ℝ) v)
      (standard d) p ε := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,fun j ↦ (h j).trans (measureReal_mono ?_ (measure_ne_top (Law (standard d)) _))⟩
  rintro x ⟨n,hn,t,ht,ho,hg⟩
  refine ⟨n,hn,t,ht,ho,fun i hi ↦ ?_⟩
  rw [Set.mem_preimage,map_sub,
    show toEuclidean d ((EuclideanSpace.equiv (Fin d) ℝ) v) = v from
      (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply v]
  exact hg i hi

#print axioms growth_of_euclidean
end
end KiwiLean.P5e.KOrder