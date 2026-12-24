import KiwiLean.R404.Dec24ShapeLiteralDamping
import KiwiLean.R404.TriangularVolumeMomentScale
import Mathlib.MeasureTheory.Function.L2Space

/-! R404 / K1613, the uncommon shortage is the *original* unmarked
shortage. Price it by Cauchy–Schwarz against a true spatial mass
moment, not by summing a probability loss once for each site tuple. -/
noncomputable section
open Set MeasureTheory Filter Function Finset
open scoped ENNReal Classical Real BigOperators
namespace KiwiLean.R404.Triangular

theorem marked_weight_le_box {m : ℕ} (B : Finset Site) (w : (Fin m → Site) → ℂ)
    {H : ℝ} (bound : ∀ x ∈ Fintype.piFinset (fun _ : Fin m => B), ‖w x‖ ≤ H) (ω : Config) :
    shapePoly (Fintype.piFinset fun _ : Fin m => B) (fun x => ‖w x‖) ω ≤
      H * (((B.filter (fun z => z ∈ originCluster ω)).card : ℝ)^m) := by
  let v (z : Site) := ({ξ | z ∈ originCluster ξ} : Set Config).indicator (fun _ => (1:ℝ)) ω
  have one : ∑ z ∈ B, v z = ((B.filter fun z => z ∈ originCluster ω).card:ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : z ∈ originCluster ω <;> simp [v,hz]
  have sums : ∑ x ∈ Fintype.piFinset (fun _ : Fin m => B), (jointOrigin x).indicator (fun _ => (1:ℝ)) ω =
      (((B.filter (fun z => z ∈ originCluster ω)).card : ℝ)^m) := by
    simp_rw [← prod_site_indicators_eq_joint]
    rw [Finset.sum_prod_piFinset B (fun _ z => v z)]
    simp [one]
  rw [←sums,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  by_cases hj : ω ∈ jointOrigin x
  · simpa only [indicator_of_mem hj,mul_one] using bound x hx
  · simp [hj]

theorem actual_bad_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B S : Set Ω} (bs : B ⊆ S) {g : Ω → ℝ} (nn : ∀ ω, 0 ≤ g ω)
    (hl : MemLp g (ENNReal.ofReal 2) μ) :
    (∫ ω in B, g ω ∂μ) ≤ Real.sqrt (∫ ω in S, (g ω)^2 ∂μ) * Real.sqrt (μ.real B) := by
  have hh : (2:ℝ).HolderConjugate 2 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num : (1:ℝ) < 2)).mpr (by norm_num)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict B) hh (ae_of_all _ nn)
    (ae_of_all _ fun _ => zero_le_one) (hl.restrict B)
    (memLp_const (1:ℝ) : MemLp _ (ENNReal.ofReal 2) (μ.restrict B))
  have hs : IntegrableOn (fun ω => (g ω)^2) S μ :=
    ((memLp_two_iff_integrable_sq hl.aestronglyMeasurable).mp (by simpa using hl)).integrableOn
  have monot := setIntegral_mono_set hs (ae_of_all _ fun ω => sq_nonneg (g ω)) bs.eventuallySubset
  simp only [mul_one,one_pow,Real.rpow_two,←Real.sqrt_eq_rpow,setIntegral_const,smul_eq_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt monot) (Real.sqrt_nonneg _))

#print axioms marked_weight_le_box
#print axioms actual_bad_cauchy
end KiwiLean.R404.Triangular
