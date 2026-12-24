import KiwiLean.R398.IteratedSubcoupling
import Mathlib.Probability.ConditionalProbability

/-! Piecewise-constant residual densities. If every disclosed test
is constant on a finer record atom, matching a fraction of those
labels does not bias the conditional distribution inside that atom.
This elementary measure statement is used for adaptive circuit
searches, including failed paired trials. -/

namespace KiwiLean.R398

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {ι : Type*}

def Atomwise (μ : Measure Z) (A : ι → Set Z) (D : Measure Z) : Prop :=
  ∀ i, D.restrict (A i) = D (A i) • (μ[|A i])

def AtomConstant (A : ι → Set Z) (E : Set Z) : Prop :=
  ∀ i, A i ⊆ E ∨ Disjoint (A i) E

theorem mass_cond_eq_restrict (μ : Measure Z) [IsFiniteMeasure μ] (A : Set Z) :
    μ A • (μ[|A]) = μ.restrict A := by
  by_cases z : μ A = 0
  · rw [z,zero_smul,Measure.restrict_eq_zero.mpr z]
  · unfold ProbabilityTheory.cond
    rw [smul_smul,ENNReal.mul_inv_cancel z (measure_ne_top μ _),one_smul]

theorem Atomwise.self (μ : Measure Z) [IsFiniteMeasure μ] (A : ι → Set Z) :
    Atomwise μ A μ := fun i => (mass_cond_eq_restrict μ (A i)).symm

theorem Atomwise.zero (μ : Measure Z) (A : ι → Set Z) : Atomwise μ A 0 := by
  intro i
  simp

theorem Atomwise.smul {μ D : Measure Z} {A : ι → Set Z}
    (h : Atomwise μ A D) (c : ℝ≥0∞) : Atomwise μ A (c • D) := by
  intro i
  rw [Measure.restrict_smul,h i,smul_smul,Measure.smul_apply,smul_eq_mul]

theorem Atomwise.sum {μ : Measure Z} {A : ι → Set Z} (mA : ∀ i, MeasurableSet (A i))
    {κ : Type*} {D : κ → Measure Z} (h : ∀ k, Atomwise μ A (D k)) :
    Atomwise μ A (Measure.sum D) := by
  intro i
  rw [Measure.restrict_sum _ (mA i),Measure.sum_apply _ (mA i)]
  ext S mS
  rw [Measure.sum_apply _ mS,Measure.smul_apply,smul_eq_mul,← ENNReal.tsum_mul_right]
  congr 1
  funext k
  rw [h k i,Measure.smul_apply,smul_eq_mul]

omit [MeasurableSpace Z] in
theorem AtomConstant.inter {A : ι → Set Z} {E F : Set Z}
    (hE : AtomConstant A E) (hF : AtomConstant A F) : AtomConstant A (E∩F) := by
  intro i
  rcases hE i with he|he
  · rcases hF i with hf|hf
    · exact Or.inl (subset_inter he hf)
    · exact Or.inr (hf.mono_right inter_subset_right)
  · exact Or.inr (he.mono_right inter_subset_left)

theorem Atomwise.cond {μ : Measure Z} [IsFiniteMeasure μ] {A : ι → Set Z} {E : Set Z}
    (mA : ∀ i, MeasurableSet (A i)) (h : AtomConstant A E) : Atomwise μ A (μ[|E]) := by
  intro i
  rcases h i with hs|hd
  · unfold ProbabilityTheory.cond at ⊢
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset hs,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply (mA i),inter_eq_self_of_subset_left hs,← smul_smul,
      ← show (μ[|A i]) = (μ (A i))⁻¹ • μ.restrict (A i) from rfl, mass_cond_eq_restrict]
  · have hd' : A i ∩ E = ∅ := disjoint_iff_inter_eq_empty.mp hd
    unfold ProbabilityTheory.cond
    rw [Measure.restrict_smul,Measure.restrict_restrict (mA i),hd',Measure.restrict_empty,smul_zero,
      Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (mA i),hd',measure_empty,mul_zero,zero_smul]

/-- Fine atom masses give the exact residual mixture. The conditional
component distributions are the original laws on fine records. -/
theorem atomwise_residual {μ D : Measure Z} [IsFiniteMeasure μ] [Countable ι]
    {A : ι → Set Z} (mA : ∀ i, MeasurableSet (A i)) (dA : Pairwise (Function.onFun Disjoint A))
    (cover : (⋃ i, A i) = univ) (hD : Atomwise μ A D) (le : D ≤ μ) :
    D + Measure.sum (fun i => (μ (A i) - D (A i)) • (μ[|A i])) = μ := by
  have he : D = Measure.sum (fun i => D (A i) • (μ[|A i])) := calc
    D = D.restrict (⋃ i, A i) := by rw [cover,Measure.restrict_univ]
    _ = _ := by
      rw [Measure.restrict_iUnion dA mA]
      congr 1
      funext i
      exact hD i
  conv_lhs => arg 1; rw [he]
  rw [Measure.sum_add_sum]
  conv_rhs => rw [← Measure.restrict_univ (μ := μ),← cover,Measure.restrict_iUnion dA mA]
  congr 1
  funext i
  rw [← add_smul,add_tsub_cancel_of_le (le (A i)),mass_cond_eq_restrict]

end
end KiwiLean.R398
