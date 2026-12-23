import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! A transversal pair of staircase tabloids necessarily has the unique Ferrers
incidence matrix. An additive separating weight provides a short extreme-point proof. -/
namespace KiwiLean.S0047
open scoped BigOperators
noncomputable section

def thresholdCell {I J : Type*} (u : I → ℤ) (v : J → ℤ) (i : I) (j : J) : ℤ :=
  if 0 < u i + v j then 1 else 0

/-- Rigidity of any strictly separated threshold matrix among *all* integer matrices
in the unit cube with its row and column margins. -/
theorem threshold_rigidity {I J : Type*} [Fintype I] [Fintype J] (u : I → ℤ) (v : J → ℤ)
    (huv : ∀ i j, u i + v j ≠ 0) (A : I → J → ℤ) (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i j, A i j ≤ 1)
    (hr : ∀ i, ∑ j, A i j = ∑ j, thresholdCell u v i j)
    (hc : ∀ j, ∑ i, A i j = ∑ i, thresholdCell u v i j) :
    A = thresholdCell u v := by
  classical
  let D (i : I) (j : J) := thresholdCell u v i j - A i j
  have hs (i j) : 0 ≤ (u i+v j)*D i j := by
    unfold D thresholdCell
    split_ifs with h
    · exact mul_nonneg h.le (by have := h1 i j; omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by have := h0 i j; omega)
  have row i : ∑ j, D i j = 0 := by simp only [D,Finset.sum_sub_distrib,hr i,sub_self]
  have col j : ∑ i, D i j = 0 := by simp only [D,Finset.sum_sub_distrib,hc j,sub_self]
  have total : ∑ i, ∑ j, (u i+v j)*D i j = 0 := by
    simp only [add_mul,Finset.sum_add_distrib]
    have r : ∑ i, ∑ j, u i * D i j = 0 := by simp only [←Finset.mul_sum,row,mul_zero,Finset.sum_const_zero]
    have c : ∑ i, ∑ j, v j * D i j = 0 := by
      rw [Finset.sum_comm]
      simp only [←Finset.mul_sum,col,mul_zero,Finset.sum_const_zero]
    rw [r,c,zero_add]
  funext i j
  have Ri : ∑ j, (u i + v j)*D i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hs i j)).mp total i (Finset.mem_univ _)
  have Cij : (u i+v j)*D i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs i j)).mp Ri j (Finset.mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp Cij).resolve_left (huv i j))).symm

def stairCell (m : ℕ) (i j : Fin m) : ℤ := if i.val+j.val < m then 1 else 0

private lemma stair_sum (m : ℕ) (i : Fin m) : ∑ j : Fin m, stairCell m i j = ((m - i.val : ℕ) : ℤ) := by
  classical
  let e : {j : Fin m // i.val+j.val < m} ≃ Fin (m-i.val) := {
    toFun := fun j => ⟨j.val.val,by have := j.property; omega⟩
    invFun := fun j => ⟨⟨j.val,by have := j.isLt; omega⟩,by change i.val+j.val < m; have := j.isLt; omega⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have H := Fintype.card_congr e
  simpa [stairCell, Fintype.card_subtype, Finset.sum_boole] using (congrArg (fun x : ℕ => (x:ℤ)) H)

theorem stair_incidence_unique {m : ℕ} (A : Fin m → Fin m → ℤ)
    (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i j, A i j ≤ 1)
    (hr : ∀ i, ∑ j, A i j = ((m - i.val : ℕ):ℤ))
    (hc : ∀ j, ∑ i, A i j = ((m - j.val : ℕ):ℤ)) : A = stairCell m := by
  let u (i : Fin m) : ℤ := 2*m-2*i.val-1
  let v (j : Fin m) : ℤ := -2*j.val
  have h (i j) : u i + v j ≠ 0 := by dsimp [u,v]; omega
  have E : thresholdCell u v = stairCell m := by
    funext i j
    have he : 0 < u i + v j ↔ i.val+j.val < m := by dsimp [u,v]; omega
    simp only [thresholdCell,stairCell,he]
  rw [←E]
  apply threshold_rigidity u v h A h0 h1
  · intro i; rw [E,stair_sum,hr]
  · intro j; rw [E,hc,←stair_sum m j]
    apply Finset.sum_congr rfl; intro i _; simp only [stairCell,add_comm]

/-- Number of labels simultaneously in color block i of one tabloid and j of another. -/
def cellCount {α : Type*} [Fintype α] {m : ℕ} (r s : α → Fin m) (i j : Fin m) : ℤ :=
  ((Finset.univ.filter fun x => r x = i ∧ s x = j).card : ℤ)

private theorem census {α : Type*} [Fintype α] {m : ℕ} (r s : α → Fin m) (i : Fin m) :
    ∑ j, cellCount r s i j = ((Finset.univ.filter fun x => r x = i).card : ℤ) := by
  classical
  simp only [cellCount,Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : r x = i <;> simp [hx]

/-- Exact incidence pattern of two actual transverse staircase labelings. -/
theorem tabloid_transversal {α : Type*} [Fintype α] {m : ℕ} (r s : α → Fin m)
    (hr : ∀ i, (Finset.univ.filter fun x => r x = i).card = m-i.val)
    (hs : ∀ j, (Finset.univ.filter fun x => s x = j).card = m-j.val)
    (ht : Function.Injective fun x => (r x,s x)) : cellCount r s = stairCell m := by
  classical
  apply stair_incidence_unique
  · intro i j; unfold cellCount; positivity
  · intro i j; unfold cellCount; norm_cast
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
    exact ht (Prod.ext (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm))
  · intro i; rw [census,hr]
  · intro j
    have H (i : Fin m) : cellCount r s i j = cellCount s r j i := by simp only [cellCount,and_comm]
    simp only [H,census,hs]

#print axioms tabloid_transversal
end
end KiwiLean.S0047
