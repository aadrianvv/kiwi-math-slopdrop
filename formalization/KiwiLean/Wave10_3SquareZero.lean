import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! Wave 10.3: the square-zero coefficient model. A coefficient is indexed by
a subset of variables; any monomial with a repeated index is set to zero.
This module introduces no probabilistic or convergence assumptions. -/
namespace KiwiLean.Wave10_3SquareZero
open Finset

variable {V R : Type*} [DecidableEq V] [CommRing R]

abbrev Coeff (V R : Type*) := Finset V → R

def mulVar (g : Coeff V R) (i : V) (S : Finset V) : R :=
  if i ∈ S then g (S.erase i) else 0

def identify (g : Coeff V R) (i j : V) (S : Finset V) : R :=
  if j ∈ S then 0 else if i ∈ S then g S - g (insert j (S.erase i)) else g S

private theorem eq_insert_erase {i : V} {s : Finset V} (h : i ∈ s) :
    insert i (s.erase i) = s := insert_erase h

theorem equal_mulVars_iff (g : Coeff V R) {i j : V} (hij : i ≠ j) :
    mulVar g i = mulVar g j ↔
      ∀ S : Finset V, i ∉ S → j ∉ S →
        g S = 0 ∧ g (insert i S) = g (insert j S) := by
  constructor
  · intro h S hi hj
    have H₁ := congrFun h (insert i S)
    have H₂ := congrFun h (insert i (insert j S))
    have Hj : (insert i (insert j S)).erase j = insert i S := by
      rw [insert_comm,erase_insert (by simp [hj,hij.symm])]
    simp [mulVar,erase_insert hi,hi,hj,hij.symm] at H₁
    have hi' : i ∉ insert j S := by simp [hi,hij]
    rw [mulVar,mulVar,ite_eq_left (mem_insert_self _ _),ite_eq_left (mem_insert_of_mem (mem_insert_self _ _)),
      erase_insert hi',Hj] at H₂
    exact ⟨H₁,H₂.symm⟩
  · intro h
    funext S
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · let T := (S.erase i).erase j
      have hTi : i ∉ T := by simp [T]
      have hTj : j ∉ T := by simp [T]
      have ei : insert i T = S.erase j := by
        dsimp only [T]
        rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hij,hi⟩)]
      have ej : insert j T = S.erase i := insert_erase (mem_erase.mpr ⟨hij.symm,hj⟩)
      simpa only [mulVar,hi,hj,ite_true,ei,ej] using (h T hTi hTj).2.symm
    · have h' := (h (S.erase i) (notMem_erase i S)
        (fun H => hj (mem_of_mem_erase H))).1
      simp [mulVar,hi,hj,h']
    · have h' := (h (S.erase j) (fun H => hi (mem_of_mem_erase H))
        (notMem_erase j S)).1
      simp [mulVar,hi,hj,h']
    · simp [mulVar,hi,hj]

/-- The diagonal collision occurs exactly when the quotient x_j=-x_i
kills the square-free coefficient array. -/
theorem equal_mulVars_iff_identify_zero (g : Coeff V R) {i j : V} (hij : i ≠ j) :
    mulVar g i = mulVar g j ↔ identify g i j = 0 := by
  rw [equal_mulVars_iff g hij]
  constructor
  · intro h
    funext S
    by_cases hj : j ∈ S
    · simp [identify,hj]
    by_cases hi : i ∈ S
    · have H := (h (S.erase i) (notMem_erase i S) (fun h => hj (mem_of_mem_erase h))).2
      rw [insert_erase hi] at H
      simp [identify,hi,hj,H]
    · simp [identify,hi,hj,(h S hi hj).1]
  · intro h S hi hj
    have H := congrFun h S
    have E := congrFun h (insert i S)
    simp [identify,hi,hj] at H
    simp [identify,hj,hij.symm,erase_insert hi] at E
    exact ⟨H,sub_eq_zero.mp E⟩

#print axioms equal_mulVars_iff_identify_zero

theorem mulVar_sq_zero (g : Coeff V R) (i : V) :
    mulVar (mulVar g i) i = 0 := by
  funext S
  by_cases h : i ∈ S <;> simp [mulVar,h]

theorem mulVar_comm (g : Coeff V R) (i j : V) :
    mulVar (mulVar g i) j = mulVar (mulVar g j) i := by
  by_cases hij : i=j
  · subst j
    rfl
  funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [mulVar,hi,hj,hij,Ne.symm hij,erase_right_comm]

/-- If the coefficient on S is nonzero, the x_i G for i outside S
are linearly independent: evaluate at S ∪ {i} to read off the i'th scalar. -/
theorem pivot_coefficients {F : Type*} [Field F] [Fintype V] (g : Coeff V F)
    (S : Finset V) (hS : g S ≠ 0) (u : V → F)
    (zero : ∀ T : Finset V, ∑ j ∈ univ \ S, u j * mulVar g j T = 0)
    (i : V) (hi : i ∉ S) : u i = 0 := by
  have H := zero (insert i S)
  rw [sum_eq_single i] at H
  · simp [mulVar,erase_insert hi,hS] at H
    exact H
  · intro j hj hji
    have H' : j ∉ insert i S := fun e => (mem_sdiff.mp hj).2
      ((mem_insert.mp e).resolve_left hji)
    simp [mulVar,H']
  · intro h
    exact (h (mem_sdiff.mpr ⟨mem_univ _,hi⟩)).elim

/-- Two fresh indices retain the coefficient. Together with the square-zero
identity, this witnesses the nonzero quadratic form used in the probability proof. -/
theorem two_fresh_coeff (g : Coeff V R) (S : Finset V) {i j : V} (hne : i ≠ j)
    (hi : i ∉ S) (hj : j ∉ S) :
    mulVar (mulVar g j) i (insert i (insert j S)) = g S := by
  unfold mulVar
  rw [ite_eq_left (mem_insert_self _ _),erase_insert (by simp [hi,hne]),
    ite_eq_left (mem_insert_self _ _),erase_insert hj]

#print axioms pivot_coefficients
#print axioms two_fresh_coeff

theorem identify_mulVar_left (g : Coeff V R) {i j : V} (hne : i ≠ j) :
    identify (mulVar g i) i j = mulVar (identify g i j) i := by
  funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [identify,mulVar,hi,hj,hne,hne.symm]

theorem identify_mulVar_right (g : Coeff V R) {i j : V} (hne : i ≠ j) :
    identify (mulVar g j) i j = fun S => -mulVar (identify g i j) i S := by
  funext S
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [identify,mulVar,hi,hj,hne.symm]

theorem identify_mulVar_other (g : Coeff V R) {i j k : V} (hi : k ≠ i) (hj : k ≠ j) :
    identify (mulVar g k) i j = mulVar (identify g i j) k := by
  funext S
  by_cases hₖ : k ∈ S <;> by_cases hᵢ : i ∈ S <;> by_cases hⱼ : j ∈ S
  all_goals simp [identify,mulVar,hₖ,hᵢ,hⱼ,hi,hj,hi.symm,hj.symm,erase_insert_of_ne,erase_right_comm]

#print axioms identify_mulVar_left
#print axioms identify_mulVar_right
#print axioms identify_mulVar_other

section Linear
variable [Fintype V]

def mulForm (g : Coeff V R) (u : V → R) : Coeff V R :=
  ∑ k, u k • mulVar g k

def identifyLinear (i j : V) : Coeff V R →ₗ[R] Coeff V R where
  toFun g := identify g i j
  map_add' x y := by
    funext S
    by_cases hj : j∈S <;> by_cases hi : i∈S <;> simp [identify,hj,hi,Pi.add_apply]; ring
  map_smul' r x := by
    funext S
    by_cases hj : j∈S <;> by_cases hi : i∈S <;> simp [identify,hj,hi,Pi.smul_apply,smul_eq_mul]; ring

/-- Substitution commutes with product by a linear form; the two identified
coefficients are replaced by their difference, as needed for collision estimates. -/
theorem identify_mulForm (g : Coeff V R) (u : V → R) {i j : V} (hne : i ≠ j) :
    identify (mulForm g u) i j =
      mulForm (identify g i j) (fun k => if k=i then u i-u j else if k=j then 0 else u k) := by
  let T := ((univ : Finset V).erase i).erase j
  have hj : j ∈ (univ : Finset V).erase i := by simp [hne.symm]
  have sumE (x : V → Coeff V R) : (∑ k, x k) = ∑ k ∈ T, x k + x j + x i := by
    rw [sum_erase_add _ _ hj,sum_erase_add _ _ (mem_univ i)]
  change identifyLinear i j (∑ k, u k • mulVar g k) = _
  rw [map_sum]
  simp_rw [map_smul]
  unfold mulForm
  rw [sumE,sumE]
  have E : (∑ k ∈ T, u k • identifyLinear i j (mulVar g k)) =
      ∑ k ∈ T, (if k=i then u i-u j else if k=j then 0 else u k) • mulVar (identify g i j) k := by
    apply sum_congr rfl
    intro k hk
    have H := mem_erase.mp hk
    have H' := ne_of_mem_erase H.2
    change u k • identify (mulVar g k) i j = _
    rw [identify_mulVar_other g H' H.1,ite_eq_right H',ite_eq_right H.1]
  rw [E]
  have Hi : identifyLinear i j (mulVar g i) = mulVar (identify g i j) i := identify_mulVar_left g hne
  have Hj : identifyLinear i j (mulVar g j) = -mulVar (identify g i j) i := identify_mulVar_right g hne
  rw [Hi,Hj]
  simp [hne.symm,sub_smul,add_comm]
  module

#print axioms identify_mulForm
end Linear
end KiwiLean.Wave10_3SquareZero
