module

public import KiwiLean.S0689.Generators
public import KiwiLean.S0689.Factorial

@[expose] public section

namespace KiwiLean.S0689

noncomputable section

open Filter Function Set Topology
open KiwiLean.S0689.Weighted
open scoped Topology

def factorialWeights : PositiveWeights where
  coeff := weight
  pos i := by
    dsimp [weight]
    positivity

def generatorBezoutA (i : ℕ) : ℤ :=
  -(((i + 1).factorial : ℤ) * ((i + 3 : ℕ) : ℤ) + 1)

def generatorBezoutB (i : ℕ) : ℤ := ((i + 1).factorial : ℤ)

theorem generator_bezout (i : ℕ) :
    generatorBezoutA i * generator i + generatorBezoutB i * generator (i + 1) = 1 := by
  have hfact₁ : (i + 1 + 2).factorial = (i + 3) * (i + 2).factorial := by
    rw [show i + 1 + 2 = (i + 2) + 1 by omega, Nat.factorial_succ]
  have hfact₂ : (i + 2).factorial = (i + 2) * (i + 1).factorial := by
    rw [show i + 2 = (i + 1) + 1 by omega, Nat.factorial_succ]
  dsimp [generatorBezoutA, generatorBezoutB, generator]
  rw [hfact₁, hfact₂]
  push_cast
  ring

theorem isCoprime_generator_succ (i : ℕ) : IsCoprime (generator i) (generator (i + 1)) := by
  exact ⟨generatorBezoutA i, generatorBezoutB i, generator_bezout i⟩

def pairCoeff (i : ℕ) : ℕ →₀ ℤ :=
  Finsupp.single i (generatorBezoutA i) + Finsupp.single (i + 1) (generatorBezoutB i)

theorem weightedSum_pairCoeff (i : ℕ) :
    General.weightedSum generator (pairCoeff i) = 1 := by
  simp only [pairCoeff, General.weightedSum]
  rw [Finsupp.sum_add_index' (fun i ↦ by simp) (fun i a b ↦ by simp [add_mul])]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  exact generator_bezout i

theorem support_pairCoeff_subset (i : ℕ) : (pairCoeff i).support ⊆ {i, i + 1} := by
  classical
  intro j hj
  rw [Finset.mem_insert, Finset.mem_singleton]
  by_cases hji : j = i
  · exact Or.inl hji
  by_cases hjs : j = i + 1
  · exact Or.inr hjs
  have hzero : pairCoeff i j = 0 := by
    simp [pairCoeff, hji, hjs]
  exact (Finsupp.mem_support_iff.mp hj hzero).elim

theorem exists_tail_weightedSum_eq_one (n : ℕ) :
    ∃ c : ℕ →₀ ℤ, General.weightedSum generator c = 1 ∧
      ∀ i ∈ c.support, n ≤ i := by
  refine ⟨pairCoeff n, weightedSum_pairCoeff n, ?_⟩
  intro i hi
  have h := support_pairCoeff_subset n hi
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> omega

theorem tendsto_weight : Tendsto weight atTop (𝓝 0) := by
  unfold weight
  simpa only [one_div] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem factorial_dense_cyclic_integerClasses :
    Tendsto (fun i ↦ integerClass generator factorialWeights (generator i)) atTop (𝓝 0) ∧
      ∀ r : ℤ, r ≠ 0 →
        (AddSubgroup.zmultiples (integerClass generator factorialWeights r)).topologicalClosure = ⊤ := by
  apply dense_cyclic_integerClasses_of_admissible generator_zero _ exists_tail_weightedSum_eq_one
  exact tendsto_weight

end

end KiwiLean.S0689
