module
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
/-! Arithmetic of the independent slots of one mixed-radix digit. -/
@[expose] public section
namespace KiwiLean.P3a
open Finset

/-- A finite family of digit slots and their place values in a full digit. -/
structure RadixCoding {ι : Type*} [Fintype ι] (q : ι → ℕ) (b : ℕ) where
  place : ι → ℕ
  pack : (∀ i, Fin (q i)) ≃ Fin b
  value : ∀ x, (pack x).val = ∑ i, place i * (x i).val

/-- Every factorization of the base has a place-value coding, including repeated factors. -/
noncomputable def factorCoding : (t : ℕ) → (q : Fin t → ℕ) → RadixCoding q (∏ i, q i)
  | 0, q => by
    classical
    have h : ∏ i, q i = 1 := by simp
    let f := (Equiv.equivPUnit.{1,1} (∀ i, Fin (q i))).trans ((Equiv.equivPUnit.{1,1} (Fin 1)).symm.trans (finCongr h.symm))
    refine ⟨fun _ => 0, f, ?_⟩
    intro x
    have hlt := (f x).isLt
    simp only [h] at hlt
    simpa using Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
  | t+1, q => by
    let R := factorCoding t (fun i => q i.succ)
    let w : Fin (t+1) → ℕ := Fin.cons 1 (fun i => q 0 * R.place i)
    have hp : (∏ i : Fin t, q i.succ) * q 0 = ∏ i, q i := by
      rw [Fin.prod_univ_succ, Nat.mul_comm]
    let e := (Fin.consEquiv (fun i => Fin (q i))).symm
    let f := ((e.trans (Equiv.prodComm _ _)).trans (Equiv.prodCongr R.pack (Equiv.refl _))).trans
      (finProdFinEquiv.trans (finCongr hp))
    refine ⟨w,f,?_⟩
    intro x
    change (x 0).val + q 0 * (R.pack fun i => x i.succ).val = _
    rw [R.value, Fin.sum_univ_succ, Finset.mul_sum]
    simp [w, Nat.mul_assoc]

end KiwiLean.P3a
