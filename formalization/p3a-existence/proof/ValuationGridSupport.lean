import EulerRayCut
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace KiwiLean.P3a
open scoped BigOperators

def natValuationGrid {ι σ : Type*} [Fintype ι] (a : σ→ℕ)
    (u : ι→σ→ℕ) (n : ι→ℕ) : σ→ℕ :=
  fun i => a i + ∑ j,n j*u j i

theorem natValuationGrid_injective {ι σ : Type*} [Fintype ι]
    (a : σ→ℕ) (u : ι→σ→ℕ) (hu : LinearIndependent ℚ (fun j i => (u j i:ℚ))) :
    Function.Injective (natValuationGrid a u) := by
  intro n m h
  have H (i : σ) : (∑ j,n j*u j i)=(∑ j,m j*u j i) :=
    Nat.add_left_cancel (congrFun h i)
  apply funext
  intro j
  have E :
      Fintype.linearCombination ℚ (fun j i => (u j i:ℚ)) (fun j => (n j:ℚ)) =
      Fintype.linearCombination ℚ (fun j i => (u j i:ℚ)) (fun j => (m j:ℚ)) := by
    funext i
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact_mod_cast H i
  have He := linearIndependent_iff_injective_fintypeLinearCombination.mp hu E
  exact_mod_cast congrFun He j

theorem natValuationGrid_mass_le {ι σ : Type*} [Fintype ι] [Fintype σ]
    (a : σ→ℕ) (u : ι→σ→ℕ) (n : ι→ℕ) (T : ℕ) (h : ∀ j,n j≤T) :
    (∑ i,natValuationGrid a u n i)≤ (∑ i,a i)+T*(∑ i,∑ j,u j i) := by
  simp only [natValuationGrid,Finset.sum_add_distrib,Finset.mul_sum]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_right _ (h j)

theorem nonzero_support_grid_lower {ι σ : Type*} [Fintype ι] [Fintype σ]
    (a : σ→ℕ) (u : ι→σ→ℕ) (hu : LinearIndependent ℚ (fun j i => (u j i:ℚ)))
    (e : (σ→ℕ)→ℤ) (he : ∀ n : ι→ℕ,e (natValuationGrid a u n)≠0) (T : ℕ) :
    ∃ S : Finset (σ→ℕ), S.card=(T+1)^Fintype.card ι ∧
      ∀ v∈S,(∑ i,v i)≤(∑ i,a i)+T*(∑ i,∑ j,u j i) ∧ e v≠0 := by
  classical
  let f (n : ι→Fin (T+1)) := natValuationGrid a u (fun j => n j)
  have hf : Function.Injective f := by
    intro n m h
    have H := natValuationGrid_injective a u hu h
    funext j
    exact Fin.ext (congrFun H j)
  refine ⟨Finset.univ.image f,?_ ,?_⟩
  · rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
  · intro v hv
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨natValuationGrid_mass_le a u (fun j => n j) T (fun j => Nat.lt_succ_iff.mp (n j).isLt),he _⟩

#print axioms nonzero_support_grid_lower
end KiwiLean.P3a
