import KiwiLean.R404.Dec24ShapeEmpiricalLaw
import KiwiLean.R404.Dec24ShapeWeightedRead

/-! R404 / K1613, §2–3: products of actual measure tests are the
finite marked-site sums used by the Fourier and multipoint arguments.
The external lattice box is fixed at each R and does not depend on the
sample. Tuples include all collisions. -/
noncomputable section
open Set MeasureTheory Filter Function Finset
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace KiwiLean.R404.Triangular

theorem finite_test_site_sum (R : ℝ) (φ : (ℝ × ℝ) →ᵇ ℝ≥0) (B : Finset Site)
    (support : ∀ z ∉ B, φ (RecordCross.areaPoint R z) = 0)
    {ω : Config} (finite : (originCluster ω).Finite) :
    (exactShapeEmpirical R ω).testAgainstNN φ = Real.toNNReal (R ^ (-volumeExponent)) *
      ∑ z ∈ B, (if z ∈ originCluster ω then φ (RecordCross.areaPoint R z) else 0) := by
  rw [exactShapeEmpirical, RecordCross.areaClusterMeasure_eval, finiteShapeSites, dite_eq_left finite]
  congr 1
  let C := finite.toFinset
  let k (z : Site) := φ (RecordCross.areaPoint R z)
  have hc : ∑ z ∈ C ∩ B, k z = ∑ z ∈ C, k z := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro z hz hnot
    exact support z (fun h => hnot (Finset.mem_inter.mpr ⟨hz,h⟩))
  rw [← hc]
  change ∑ z ∈ C ∩ B, k z = ∑ z ∈ B, if z ∈ originCluster ω then k z else 0
  rw [← Finset.sum_filter]
  congr 1
  ext z
  simp [C,and_comm]

theorem exactShape_test_polynomial (R : ℝ) {m : ℕ} (φ : Fin m → (ℝ × ℝ) →ᵇ ℝ≥0) (B : Finset Site)
    (support : ∀ i z, z ∉ B → φ i (RecordCross.areaPoint R z) = 0)
    {ω : Config} (finite : (originCluster ω).Finite) :
    (∏ i, (exactShapeEmpirical R ω).testAgainstNN (φ i)) =
      (Real.toNNReal (R ^ (-volumeExponent)))^m *
        shapePoly (Fintype.piFinset (fun _ : Fin m => B))
          (fun x => ∏ i, φ i (RecordCross.areaPoint R (x i))) ω := by
  simp_rw [finite_test_site_sum R _ B (support _) finite]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ω ∈ jointOrigin x
  · rw [indicator_of_mem h]; exact Finset.prod_congr rfl fun i _ => ite_eq_left (h i)
  · rw [indicator_of_notMem h]
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, x i ∈ originCluster ω from h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

#print axioms finite_test_site_sum
#print axioms exactShape_test_polynomial
end KiwiLean.R404.Triangular
