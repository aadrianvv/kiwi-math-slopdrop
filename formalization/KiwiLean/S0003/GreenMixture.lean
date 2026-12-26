import KiwiLean.S0003.GreenSplit

/-! Energy of a mixture of local probability laws. A diagonal
relative error and an absolute bound on the remaining interactions
give a uniform comparison with the sum of local self-energies. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Green

variable {ι : Type*} [Fintype ι]

def mix (s : Split ι) (G : ι → ι → ℝ) :=
  ∑ i, ∑ j, s.p i * s.p j * G i j

lemma mix_estimate {G : ι → ι → ℝ} {e : ι → ℝ} {η B : ℝ} (s : Split ι)
    (b : 0 ≤ B)
    (diag : ∀ i, |G i i - e i| ≤ η * e i) (cross : ∀ i j, i ≠ j → |G i j| ≤ B) :
    |mix s G - selfCost s e| ≤ η * selfCost s e + B := by
  classical
  let D (i j : ι) := if i = j then e i else 0
  have K : mix s D = selfCost s e := by
    simp [mix,selfCost,D,sq]
  have H (i j : ι) : |G i j - D i j| ≤ η * D i j + B := by
    unfold D
    by_cases h : i = j
    · subst j
      simpa using (diag i).trans (le_add_of_nonneg_right b)
    simpa [h] using cross i j h
  have J (i : ι) : |(∑ j, s.p i * s.p j * G i j) - ∑ j, s.p i * s.p j * D i j| ≤
      η * (∑ j, s.p i * s.p j * D i j) + s.p i*B := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have E (j : ι) : |s.p i * s.p j * G i j - s.p i * s.p j * D i j| ≤
        η * (s.p i*s.p j*D i j) + s.p i*s.p j*B := by
      have m := mul_nonneg (s.nn i) (s.nn j)
      rw [←mul_sub,abs_mul,abs_of_nonneg m]
      exact (mul_le_mul_of_nonneg_left (H i j) m).trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum (fun j _ => E j)).trans ?_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,s.sum,mul_one]
  rw [←K,mix,mix,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => J i).trans ?_)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,s.sum,one_mul]

/-- A local probability law for group i is represented by an
element of Ω i. The kernel matrix includes both diagonal and
off-diagonal interactions. Each C i is the reference capacity. -/
structure Comparison {ι : Type*} (Ω : ι → Type*) (C : ι → ℝ)
    (G : (∀ i, Ω i) → ι → ι → ℝ) (η B : ℝ) where
  positive : ∀ i, 0 < C i
  energy : ∀ i, Ω i → ℝ
  minimize : ∀ i, IsGLB (range (energy i)) (1/C i)
  local_error : ∀ w i, |G w i i - energy i (w i)| ≤ η * energy i (w i)
  cross : ∀ w i j, i ≠ j → |G w i j| ≤ B

def costs {Ω : ι → Type*} (G : (∀ i, Ω i) → ι → ι → ℝ) :=
  {y : ℝ | ∃ (s : Split ι) (w : ∀ i, Ω i), mix s (G w) = y}

def minimumEnergy {Ω : ι → Type*} (G : (∀ i, Ω i) → ι → ι → ℝ) := sInf (costs G)

end Green
end KiwiLean.S0003
