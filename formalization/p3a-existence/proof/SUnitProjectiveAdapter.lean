import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Finiteness

namespace KiwiLean.P3a
open scoped BigOperators

def projectiveUnitTail (m : ℕ) (Γ : Subgroup ℚˣ) : Set (Fin m→ℚˣ) :=
  {x | (∀ i,x i∈Γ) ∧ (∑ i,(-1:ℚ)*(x i:ℚ))=1 ∧
    ∀ I : Finset (Fin m), I.Nonempty → (∑ i∈I,(-1:ℚ)*(x i:ℚ))≠0}

def unitRatios (m : ℕ) (u : Fin (m+1)→ℚˣ) (i : Fin m) : ℚˣ := u i.succ / u 0

def projectivizeUnit (m : ℕ) (u : Fin (m+1)→ℚˣ) (j : Fin (m+1)) : ℚ :=
  (u j:ℚ)/(u 0:ℚ)

theorem unitRatios_mem {m : ℕ} (Γ : Subgroup ℚˣ) (u : Fin (m+1)→ℚˣ)
    (hu : ∀ i,u i∈Γ) (h0 : (∑ i,(u i:ℚ))=0)
    (hmin : ∀ I : Finset (Fin (m+1)), I ⊂ Finset.univ → I.Nonempty → (∑ j∈I,(u j:ℚ))≠0) :
    unitRatios m u ∈ projectiveUnitTail m Γ := by
  classical
  have hn := (u 0).ne_zero
  have H (i : Fin m) : ((unitRatios m u i : ℚˣ):ℚ) = (u i.succ:ℚ)/(u 0:ℚ) := by
    simp [unitRatios,div_eq_mul_inv]
  refine ⟨fun i => Γ.div_mem (hu _) (hu _),?_,?_⟩
  · rw [Fin.sum_univ_succ] at h0
    simp_rw [H,←mul_div_assoc,←Finset.sum_div,←Finset.mul_sum]
    rw [show (∑ i : Fin m,(u i.succ:ℚ))=-(u 0:ℚ) by linarith only [h0]]
    rw [neg_one_mul,neg_neg,div_self hn]
  · intro I hI he
    let J := I.image (Fin.succ : Fin m→Fin (m+1))
    have hJ : J ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,?_⟩
      intro h
      obtain ⟨j,hj,h0⟩ := Finset.mem_image.mp (show (0:Fin (m+1))∈J from h.symm ▸ Finset.mem_univ _)
      exact Fin.succ_ne_zero _ h0
    have HJ := hmin J hJ (hI.image _)
    apply HJ
    rw [Finset.sum_image (Fin.succ_injective m).injOn]
    simp_rw [H,←mul_div_assoc,←Finset.sum_div,←Finset.mul_sum] at he
    have H := (div_eq_zero_iff.mp he).resolve_right hn
    simpa using H

/-- Once the ordinary unit-equation theorem is available, all ordered
nondegenerate projective zero-sum patterns of fixed size form a finite list. -/
theorem finite_unit_projective_patterns {m : ℕ} (Γ : Subgroup ℚˣ)
    (H : (projectiveUnitTail m Γ).Finite) :
    {r : Fin (m+1)→ℚ | ∃ u : Fin (m+1)→ℚˣ, (∀ i,u i∈Γ) ∧ (∑ i,(u i:ℚ))=0 ∧
      (∀ I : Finset (Fin (m+1)), I ⊂ Finset.univ → I.Nonempty → (∑ j∈I,(u j:ℚ))≠0)
      ∧ r=projectivizeUnit m u}.Finite := by
  let f (x : Fin m→ℚˣ) (j : Fin (m+1)) : ℚ := Fin.cases 1 (fun i => (x i:ℚ)) j
  apply (H.image f).subset
  rintro r ⟨u,hu,h₀,hmin,rfl⟩
  refine ⟨unitRatios m u,unitRatios_mem Γ u hu h₀ hmin,?_⟩
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [f,projectivizeUnit,(u 0).ne_zero]
  · simp [f,unitRatios,projectivizeUnit,div_eq_mul_inv]

#print axioms finite_unit_projective_patterns
end KiwiLean.P3a
