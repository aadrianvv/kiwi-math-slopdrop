import KiwiLean.R404.Dec23ReservoirMarginals
import KiwiLean.R404.ReservoirProductInversion
import KiwiLean.R404.TriangularFixedReservoirTransfer

/-! R404 §§8–9: from actual exterior record laws to a positive
whole-plane finite-cluster atom. The conditional product law is
derived from the existing record independence, not assumed anew. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404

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

