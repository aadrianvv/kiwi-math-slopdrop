module

public import KiwiLean.R192.BernoulliReplacement
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! # Conditioning an actual finite product of Bernoulli labels at one mark -/

namespace KiwiLean.R192.BernoulliCube

open BernoulliReplacement
open scoped BigOperators
noncomputable section

def bitWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

variable {ι : Type*} [Fintype ι]

def labelWeight (p : ℝ) (η : ι → Bool) : ℝ := ∏ j, bitWeight p (η j)

def expectation [DecidableEq ι] (p : ℝ) (H : (ι → Bool) → ℝ) : ℝ := ∑ η, labelWeight p η * H η

theorem labelWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η : ι → Bool) :
    0 ≤ labelWeight p η :=
  Finset.prod_nonneg (fun j _ => by cases h : η j <;> simp [bitWeight, hp0, sub_nonneg.mpr hp1])

theorem bit_split [DecidableEq ι] (p : ℝ) (i : ι) (H : (ι → Bool) → ℝ) :
    expectation p H =
      ∑ o : {j // j ≠ i} → Bool, labelWeight p o *
        mean p (fun b => H ((Equiv.funSplitAt i Bool).symm (b, o))) := by
  classical
  let e := Equiv.funSplitAt i Bool
  have hp (η : ι → Bool) :
      labelWeight p η = bitWeight p (η i) * labelWeight p (e η).2 := by
    unfold labelWeight
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    congr 1
    exact Finset.prod_subtype _ (fun j => by simp) _
  unfold expectation
  calc
    _ = ∑ z : Bool × ({j // j ≠ i} → Bool),
        (bitWeight p z.1 * labelWeight p z.2) * H (e.symm z) := by
      apply Fintype.sum_equiv e
      intro n
      rw [hp n, Equiv.symm_apply_apply]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro o _
      rw [Fintype.sum_bool]
      simp [bitWeight, mean]
      ring

theorem expectation_bit_replacement [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ι) (H : (ι → Bool) → ℝ)
    (hmono : ∀ o : {j // j ≠ i} → Bool,
      H ((Equiv.funSplitAt i Bool).symm (false, o)) ≤
        H ((Equiv.funSplitAt i Bool).symm (true, o))) :
    p * expectation p H ≤ expectation p (fun η => indicator (η i) * H η) := by
  rw [bit_split p i H, bit_split p i (fun η => indicator (η i) * H η), Finset.mul_sum]
  simp_rw [mul_left_comm p]
  have hbit (b : Bool) (o : {j // j ≠ i} → Bool) :
      (Equiv.funSplitAt i Bool).symm (b, o) i = b := by
    exact congrArg Prod.fst ((Equiv.funSplitAt i Bool).apply_symm_apply (b, o))
  simp_rw [hbit]
  exact weighted_replacement_le hp0 hp1 (labelWeight p)
    (fun o b => H ((Equiv.funSplitAt i Bool).symm (b, o))) (labelWeight_nonneg hp0 hp1) hmono

end
end KiwiLean.R192.BernoulliCube
