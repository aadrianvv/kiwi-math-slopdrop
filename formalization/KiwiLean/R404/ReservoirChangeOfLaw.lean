import KiwiLean.R404.ReservoirProductInversion
import Mathlib.Probability.ConditionalProbability

/-! The exact-size atom under the tilted product law pays at most one
fixed density factor for each tilted reservoir. The anchor stays unchanged. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace KiwiLean.R404

variable {ι : Type*} [Fintype ι]

theorem product_shell_le_of_marginal {P Q : ι → Measure ℕ}
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (D : ι → ℝ≥0∞) (hD : ∀ i, D i ≠ ∞)
    (h : ∀ i, Q i ≤ D i • P i) (n : ℕ) :
    reservoirProductMass Q n ≤
      ((∏ i,D i).toReal) * reservoirProductMass P n := by
  classical
  let A : Set (ι → ℕ) := {x | reservoirVolume x = n}
  let K := ∏ i, D i
  have Kfin : K ≠ ∞ := ENNReal.prod_ne_top (fun i _ => hD i)
  have he (m : Measure (ι → ℕ)) : (∑' x : A, m {x.val}) = m A := by
    simpa only [preimage_id_eq,id_eq] using tsum_measure_preimage_singleton (μ := m)
      (f := id) (to_countable A) (fun _ _ => by simp)
  have hsing (x : ι → ℕ) : (Measure.pi Q) {x} ≤ K * (Measure.pi P) {x} := by
    rw [Measure.pi_singleton,Measure.pi_singleton,← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i _
    exact Measure.le_iff'.mp (h i) _
  have H : (Measure.pi Q) A ≤ K * (Measure.pi P) A := by
    rw [← he (Measure.pi Q), ← he (Measure.pi P), ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun x => hsing x.val)
  have Pfin : (Measure.pi P) A ≠ ∞ := by finiteness
  have Kp : K * (Measure.pi P) A ≠ ∞ := ENNReal.mul_ne_top Kfin Pfin
  exact ((ENNReal.toReal_mono Kp H).trans_eq (ENNReal.toReal_mul))

def tiltedReservoir (μ : Measure ℕ) (A : Set ℕ) (t : ℝ≥0∞) : Measure ℕ :=
  (1-t) • μ + t • ProbabilityTheory.cond μ A

theorem tiltedReservoir_le_of_tail (μ : Measure ℕ) (A : Set ℕ) (t δ : ℝ≥0∞)
    (ht : t ≤ 1) (hδ : δ ≤ μ A) :
    tiltedReservoir μ A t ≤ (1+δ⁻¹) • μ := by
  have hcond : ProbabilityTheory.cond μ A ≤ δ⁻¹ • μ := by
    unfold ProbabilityTheory.cond
    gcongr
    exact Measure.restrict_le_self
  apply Measure.le_iff'.mpr
  intro S
  simp only [tiltedReservoir,Measure.add_apply,Measure.smul_apply,smul_eq_mul,add_mul,one_mul]
  have H1 : (1 - t) * μ S ≤ μ S :=
    (mul_le_mul_left (tsub_le_self : 1 - t ≤ 1) (μ S)).trans_eq (one_mul _)
  have H2 : t * ProbabilityTheory.cond μ A S ≤ ProbabilityTheory.cond μ A S :=
    (mul_le_mul_left ht _).trans_eq (one_mul _)
  exact add_le_add H1 (H2.trans (Measure.le_iff'.mp hcond S))

theorem tiltedReservoir_isProbability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (hA : μ A ≠ 0) (t : ℝ≥0∞) (ht : t ≤ 1) :
    IsProbabilityMeasure (tiltedReservoir μ A t) := by
  constructor
  have hcond : ProbabilityTheory.cond μ A univ = 1 := by
    rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hA (by finiteness)]
  simp only [tiltedReservoir,Measure.add_apply,Measure.smul_apply,
    smul_eq_mul,measure_univ,hcond,mul_one]
  exact tsub_add_cancel_of_le ht

#print axioms product_shell_le_of_marginal
#print axioms tiltedReservoir_le_of_tail
#print axioms tiltedReservoir_isProbability

end KiwiLean.R404
