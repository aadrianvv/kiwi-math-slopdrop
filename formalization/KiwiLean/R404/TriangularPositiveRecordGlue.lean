import KiwiLean.R404.ReservoirProductInversion
import KiwiLean.R404.TriangularFixedReservoirTransfer

/-! R404 §§8–9: from actual exterior record laws to a positive
whole-plane finite-cluster atom. The conditional product law is
derived from the existing record independence, not assumed anew. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404
namespace ReservoirPartition

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Set Ω} {V : Ω → ℕ∞} (R : ReservoirPartition μ S V ι)

def marginal (i : ι) (k : Fin (R.count i)) : Measure ℕ :=
  (μ[|R.record i]).map (R.hiddenMass i k)

theorem isProbabilityMeasure_marginal (i : ι) (hi : μ (R.record i) ≠ 0) (k : Fin (R.count i)) :
    IsProbabilityMeasure (R.marginal i k) := by
  let : IsProbabilityMeasure (μ[|R.record i]) := cond_isProbabilityMeasure hi
  exact (Measure.isProbabilityMeasure_map_iff (R.measurable_hidden i k).aemeasurable).mpr inferInstance

omit [IsFiniteMeasure μ] in
theorem conditional_sum_eq_reservoirProductMass (i : ι) (hi : μ (R.record i) ≠ 0) (n : ℕ) :
    (μ[|R.record i]).real {ω | ∑ k, R.hiddenMass i k ω = n} =
      reservoirProductMass (R.marginal i) n := by
  let h (ω : Ω) : Fin (R.count i) → ℕ := fun k => R.hiddenMass i k ω
  let A : Set (Fin (R.count i) → ℕ) := {u | reservoirVolume u = n}
  have hm : Measurable h := Measurable.of_eval (R.measurable_hidden i)
  have he : (μ[|R.record i]).map h = Measure.pi (R.marginal i) :=
    (R.independent_hidden i hi).map_fun_eq_pi_map
      (fun k => (R.measurable_hidden i k).aemeasurable)
  calc
    _ = ((μ[|R.record i]).map h).real A :=
      (map_measureReal_apply hm (Set.to_countable A).measurableSet).symm
    _ = _ := by rw [he]; rfl

theorem real_record_atom_eq_productMass (i : ι) (hi : μ (R.record i) ≠ 0)
    (n : ℕ) (hn : R.exteriorMass i ≤ n) :
    μ.real (R.record i ∩ {ω | V ω = (n:ℕ∞)}) =
      μ.real (R.record i) * reservoirProductMass (R.marginal i) (n-R.exteriorMass i) := by
  let A : Set Ω := {ω | ∑ k, R.hiddenMass i k ω = n-R.exteriorMass i}
  have E : R.record i ∩ {ω | V ω = (n:ℕ∞)} = R.record i ∩ A := by
    ext ω
    constructor
    · rintro ⟨hw,hv⟩
      change V ω = (n:ℕ∞) at hv
      have H := R.mass_add i ω hw
      rw [hv,ENat.toNat_natCast] at H
      exact ⟨hw,by change ∑ k, R.hiddenMass i k ω = n-R.exteriorMass i; omega⟩
    · rintro ⟨hw,ha⟩
      have hw' : ω ∈ finiteShell S V := R.covers ▸ mem_iUnion.mpr ⟨i,hw⟩
      have H := R.mass_add i ω hw
      change ∑ k, R.hiddenMass i k ω = n-R.exteriorMass i at ha
      refine ⟨hw,?_⟩
      change V ω = (n:ℕ∞)
      rw [← ENat.natCast_toNat hw'.2]
      exact_mod_cast (show (V ω).toNat = n by omega)
  have H := congrArg ENNReal.toReal (cond_mul_eq_inter (R.measurable_record i) A μ)
  rw [ENNReal.toReal_mul] at H
  change (μ[|R.record i]).real A * μ.real (R.record i) = μ.real (R.record i ∩ A) at H
  rw [E,← H,mul_comm]
  exact congrArg (μ.real (R.record i) * ·) (R.conditional_sum_eq_reservoirProductMass i hi _)

/-- Add only the good records. The exterior condition and the good
record selection are not imposed on the independent hidden variables. -/
theorem atom_lower_of_good_product_records (hV : Measurable V) (n : ℕ) (I : Finset ι)
    {c : ℝ} (h : ∀ i ∈ I, μ (R.record i) ≠ 0 ∧ R.exteriorMass i ≤ n ∧
      c ≤ reservoirProductMass (R.marginal i) (n-R.exteriorMass i)) :
    c*(∑ i ∈ I, μ.real (R.record i)) ≤ μ.real {ω | V ω = (n:ℕ∞)} := by
  let A (i : ι) := R.record i ∩ {ω | V ω = (n:ℕ∞)}
  have hm (i : ι) : MeasurableSet (A i) :=
    (R.measurable_record i).inter ((measurableSet_singleton (n:ℕ∞)).preimage hV)
  have hd : (↑I : Set ι).PairwiseDisjoint A :=
    fun i _ j _ hij => (R.disjoint_record hij).mono inter_subset_left inter_subset_left
  calc
    _ = ∑ i ∈ I, c*μ.real (R.record i) := Finset.mul_sum ..
    _ ≤ ∑ i ∈ I, μ.real (A i) := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hp,hn,hm⟩ := h i hi
      change c*μ.real (R.record i) ≤ μ.real (R.record i ∩ {ω | V ω = (n:ℕ∞)})
      rw [R.real_record_atom_eq_productMass i hp n hn,mul_comm c]
      exact mul_le_mul_of_nonneg_left hm measureReal_nonneg
    _ = μ.real (⋃ i ∈ I, A i) :=
      (measureReal_biUnion_finset hd (fun i _ => hm i) (fun _ _ => measure_ne_top _ _)).symm
    _ ≤ _ := measureReal_mono (iUnion₂_subset fun _ _ => inter_subset_right) (measure_ne_top μ _)

end ReservoirPartition

namespace Triangular

/-- Exact averaging at fixed k: the exterior-good mass contributes
the one-arm factor and the conditional local limit contributes the
single lattice spacing factor. All rates in the input can depend on
x and k but remain fixed as R grows. -/
theorem fixedReservoirLowerBound_of_positive_record_atoms
    {x s a c : ℝ} (hs : 0 < s) (ha : 0 < a) (hc : 0 < c)
    (records : ∀ᶠ R : ℝ in atTop,
      let l := ⌊R/s⌋₊
      let p := nearCriticalProbability x R
      let n := ⌊R^volumeExponent⌋₊
      ∃ (ι : Type) (S : Set Config) (Q : ReservoirPartition (siteLaw p) S clusterVolume ι) (I : Finset ι),
        a*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (Q.record i) ∧
        ∀ i ∈ I, siteLaw p (Q.record i) ≠ 0 ∧ Q.exteriorMass i ≤ n ∧
          c/(l:ℝ)^volumeExponent ≤ reservoirProductMass (Q.marginal i) (n-Q.exteriorMass i)) :
    FixedReservoirLowerBound x := by
  refine ⟨s,a*c,hs,mul_pos ha hc,?_⟩
  filter_upwards [eventually_ge_atTop s,records] with R hR h
  let l := ⌊R/s⌋₊
  let p := nearCriticalProbability x R
  let n := ⌊R^volumeExponent⌋₊
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.le_floor
    (by simpa only [one_mul,Nat.cast_one] using (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hR)))
  obtain ⟨ι,S,Q,I,hm,hA⟩ := h
  have H := Q.atom_lower_of_good_product_records measurable_clusterVolume n I hA
  change a*c*(l:ℝ)^(-(armExponent+volumeExponent)) ≤ fullVolumeMass p n
  calc
    _ = (c/(l:ℝ)^volumeExponent)*(a*(l:ℝ)^(-armExponent)) := by
      rw [show -(armExponent+volumeExponent) = -armExponent-volumeExponent by ring,
        Real.rpow_sub hl]
      ring
    _ ≤ (c/(l:ℝ)^volumeExponent)*(∑ i ∈ I, (siteLaw p).real (Q.record i)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := H

#print axioms ReservoirPartition.atom_lower_of_good_product_records
#print axioms fixedReservoirLowerBound_of_positive_record_atoms

end Triangular
end KiwiLean.R404

