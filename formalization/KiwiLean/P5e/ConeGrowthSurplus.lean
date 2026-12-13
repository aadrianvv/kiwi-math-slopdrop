import KiwiLean.P5e.ConeGrowthGrid
import KiwiLean.P5e.ConeGapTransfer

/-! No measurable choice of a longest anchored chain is needed.
A pathwise inclusion into a measurable good-grid event and one
common oscillation event suffices. -/
namespace KiwiLean.P5e.KOrder
open MeasureTheory ProbabilityTheory KiwiLean.P5d KiwiLean.P5e.Squash Real
open KiwiLean.P5e.Bonus (meshMargin meshSteps)
open scoped NNReal
noncomputable section

variable {d N : ℕ} {K : Set (VectorD d)} {v : VectorD d} {T H a : ℝ}
    {B : ProbabilityMeasure (WalkPath d)}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {X : Ω → ℕ → VectorD d}

theorem growth_surplus (hk : Pointed K) (hv : v ∈ interior K) (h0 : v ≠ 0)
    (hi : WalkIID X (P : Measure Ω)) (hB : BrownianMesh X (P : Measure Ω) B)
    (ha : 1 ≤ a) (hu : AdmitsUnit K (a • v)) (hN : 1 < N) (ht : T ≤ N)
    (hy : ∃ m : ℕ, N = 2^m)
    (hc : 2 * traceVariance X (P : Measure Ω) ≤ (((N-1:ℕ):ℝ)+1)*(meshMargin N)^2)
    (hd : (meshLaw (N-1) B : Measure (Fin (N-1+2) → VectorD d)).real
      (endpointLarge (N-1) (meshMargin N)) ≤ 1/256)
    (he : 1/16 ≤ (RestartD.Law B).real
      {x | ∃ n : ℕ, H/8 ≤ n ∧ AnchoredWitness K v x T n}) :
    3/128 ≤ surplus K (a • v) B (N-1) (meshSteps N (H/a)) (meshMargin N) := by
  let E := meshSample (N-1) ⁻¹' gridGap K (a • v) (N-1) (meshSteps N (H/a)) (14*meshMargin N)
  let Z := badMesh (d := d) (N-1) (6*meshMargin N)
  have hm : MeasurableSet E := (gridGap_open _ _ _ _ _).measurableSet.preimage
    (meshSample_continuous _).measurable
  have hh : {x : RestartD.Path d | ∃ n : ℕ, H/8 ≤ n ∧ AnchoredWitness K v x T n} ⊆
      window N ⁻¹' (E ∪ Z) := by
    rintro x ⟨n,hn,h⟩
    by_cases hz : window N x ∈ Z
    · exact Or.inr hz
    exact Or.inl (h.grid hk hv h0 ha hu hN ht hz hn)
  have hw : HasLaw (window N) (B : Measure (WalkPath d)) (RestartD.Law B) :=
    RestartD.normWindow_law hB (r := ⟨N,Nat.cast_nonneg _⟩)
      (show (0:ℝ) < N by positivity)
  have hmap : (RestartD.Law B).real (window N ⁻¹' (E ∪ Z)) =
      (B : Measure (WalkPath d)).real (E ∪ Z) :=
    hw.measureReal_eq (p := fun w ↦ w ∈ E ∪ Z) (hm.union (badMesh_open _ _).measurableSet)
  have hprob := he.trans (measureReal_mono hh (measure_ne_top (RestartD.Law B) _))
  rw [hmap] at hprob
  obtain ⟨m,hm'⟩ := hy
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have hu' : 0 < meshMargin N := by unfold meshMargin; positivity
  have hz : (B : Measure (WalkPath d)).real Z ≤ 2*(1/256) :=
    (hi.brownian_oscillation hB (show N-1+1 = 2^m by omega) hu' hc).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))
  have hE : 1/32 ≤ (B : Measure (WalkPath d)).real E := by
    linarith only [hprob.trans (measureReal_union_le E Z),hz]
  rw [surplus,meshLaw_real _ _ (gridGap_open _ _ _ _ _).measurableSet]
  unfold E at hE
  linarith only [hE,hd]

#print axioms growth_surplus
end
end KiwiLean.P5e.KOrder