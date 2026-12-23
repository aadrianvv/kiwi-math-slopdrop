import Mathlib.GroupTheory.Perm.Cycle.Type
import KiwiLean.S0047.SignOrbit

/-! Exact sign location for every complex self-conjugate Specht, from the physical
tableau-transposition permutation. The exponent is half the number of off-diagonal cells. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

def durfee (μ : YoungDiagram) : ℕ := (μ.cells.filter fun x => x.1=x.2).card
def signFlip (μ : YoungDiagram) : Bool := decide (Even ((μ.card-durfee μ)/2))

private lemma fixed_diagonal {n : ℕ} {μ : YoungDiagram} (hμ : μ.transpose=μ) (t : Tableau n μ) :
    Fintype.card (Function.fixedPoints (transposeLabels hμ t)) = durfee μ := by
  classical
  have H (i : Fin n) : transposeLabels hμ t i = i ↔ (t i).val.1 = (t i).val.2 := by
    constructor
    · intro hi
      have h := transposeLabels_apply hμ t i; rw [hi] at h; exact congrArg Prod.fst h
    · intro h; apply t.injective; apply Subtype.ext; rw [transposeLabels_apply]; exact Prod.ext h.symm h
  let e : Function.fixedPoints (transposeLabels hμ t) ≃ {c // c ∈ μ.cells.filter fun x => x.1=x.2} := {
    toFun := fun i => ⟨(t i.val).val,Finset.mem_filter.mpr ⟨(t i.val).property,(H i.val).mp i.property⟩⟩
    invFun := fun c =>
      let y : μ.cells := ⟨c.val,(Finset.mem_filter.mp c.property).1⟩
      ⟨t.symm y,(H _).mpr (by simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp c.property).2)⟩
    left_inv := by intro i; apply Subtype.ext; exact t.symm_apply_apply _
    right_inv := by intro c; apply Subtype.ext; simp only [Equiv.apply_symm_apply] }
  simpa only [durfee,Fintype.card_coe] using Fintype.card_congr e

theorem transposeLabels_sign {n : ℕ} {μ : YoungDiagram} (hμ : μ.transpose = μ) (t : Tableau n μ) :
    signC (transposeLabels hμ t) = flipSign ℂ (signFlip μ) := by
  let w := transposeLabels hμ t
  have h2 : w ^ 2 = 1 := by
    apply Equiv.ext; intro i; change w (w i)=i; exact transposeLabels_involutive hμ t i
  have M := Equiv.Perm.sign_of_pow_two_eq_one h2
  rw [fixed_diagonal hμ t,Fintype.card_fin] at M
  have ht : n = μ.card := by simpa using Fintype.card_congr t
  change signC w = flipSign ℂ (signFlip μ)
  rw [signC_def,M,ht]
  by_cases h : Even ((μ.card-durfee μ)/2)
  · rw [h.neg_one_pow]; simp [signFlip,flipSign,h]
  · have ho := Nat.not_even_iff_odd.mp h
    rw [ho.neg_one_pow]; simp [signFlip,flipSign,h]

#print axioms transposeLabels_sign
end
end KiwiLean.S0047
