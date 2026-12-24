import KiwiLean.R007.CentralBuffer
import KiwiLean.R007.AverageBallot

/-! # A positive ballot contribution with bounded terminal charge

The endpoint cutoff in the cubic argument is essential for avoiding
an extra loss when the two partition charges are matched.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT

theorem terminal_cap {d : ℕ} (x : Fin d → ℕ) {k : ℕ} (h : d ≤ k) :
    cappedMass k x = arrayMass x := by
  apply sum_congr rfl
  intro i _
  rw [min_eq_right (i.isLt.trans_le h)]

def charge {n : ℕ} (u : atArea n) :=
  n.sqrt + arrayMass u.val.counts.2 - arrayMass u.val.counts.1

theorem charge_eq {n : ℕ} (u : atArea n) (h : allowance n.sqrt u.val) :
    charge u + arrayMass u.val.counts.1 = n.sqrt + arrayMass u.val.counts.2 := by
  have he := h u.val.d le_rfl
  rw [terminal_cap _ le_rfl,terminal_cap _ le_rfl,add_comm] at he
  exact Nat.sub_add_cancel he

def carrier (n : ℕ) (A : ℝ) :=
  {u : atArea n // central n u.val.d ∧ allowance n.sqrt u.val ∧ (charge u:ℝ) ≤ A}

noncomputable instance carrierFinite (n : ℕ) (A : ℝ) : Fintype (carrier n A) := by
  classical
  unfold carrier
  infer_instance

private theorem terminal_eq {n : ℕ} (u : atArea n) (b : Fin n.sqrt → Bool)
    (h : safe (weightedStep u) n.sqrt b) :
    (charge (scramble b u):ℝ) =
      (n.sqrt:ℝ) + ∑ i, (signStep (weightedStep u i) (b i):ℝ) := by
  have he := weighted_cuts u b n.sqrt
  have hw (i : Fin n.sqrt) : min 1 ((n.sqrt:ℝ)/(i.val+1)) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast i.isLt
  simp only [hw,one_mul,terminal_cap _ (side_le_root (scramble b u))] at he
  have ht := charge_eq (scramble b u) (safe_allowance u b h)
  have hc := congrArg (fun z : ℕ => (z:ℝ)) ht
  push_cast at hc
  linarith

open Classical in
private theorem bounded_paths (n : ℕ) (A : ℝ) :
    (∑ u : atArea n, if central n u.val.d then
       (cappedPaths A (weightedStep u) n.sqrt:ℝ) else 0) ≤
      (2:ℝ)^n.sqrt * Fintype.card (carrier n A) := by
  classical
  let f (u : atArea n) := if central n u.val.d ∧ allowance n.sqrt u.val ∧
    (charge u:ℝ) ≤ A then (1:ℝ) else 0
  have he : (∑ u : atArea n, f u) = (Fintype.card (carrier n A):ℝ) := by
    unfold carrier
    rw [Fintype.card_subtype]
    simp [f]
  have hf (u) : 0 ≤ f u := by unfold f; split <;> norm_num
  calc
    _ ≤ ∑ u : atArea n, ∑ b : Fin n.sqrt → Bool, f (shuffle b u) := by
      apply sum_le_sum
      intro u _
      split
      · rename_i hu
        rw [cappedPaths,Nat.cast_sum]
        apply sum_le_sum
        intro b _
        change _ ≤ f (scramble b u)
        split
        · rename_i hb
          have ht : (charge (scramble b u):ℝ) ≤ A := by
            rw [terminal_eq u b hb.1]
            simpa using hb.2
          have hs : central n (scramble b u).val.d := hu
          simp [f,hs,ht,safe_allowance u b hb.1]
        · simpa using hf (scramble b u)
      exact sum_nonneg (fun _ _ => hf _)
    _ = _ := by
      rw [sum_comm]
      simp_rw [Equiv.sum_comp _ f,he]
      simp

theorem carrier_average (n : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    (n.sqrt:ℝ) * (centralCard n * (A^2 - (n.sqrt:ℝ)^2) -
      3 * ∑ u : atArea n, energy (weightedStep u)) ≤ (Fintype.card (carrier n A):ℝ) * A^3 := by
  classical
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 ^ n.sqrt by positivity)
  have he (u : atArea n) :
      (2:ℝ)^n.sqrt * ((n.sqrt:ℝ) * ((if central n u.val.d then (1:ℝ) else 0) *
        (A^2 - (n.sqrt:ℝ)^2) - 3 * energy (weightedStep u))) ≤
      (if central n u.val.d then (cappedPaths A (weightedStep u) n.sqrt:ℝ) else 0) * A^3 := by
    split
    · convert capped_cubic_ballot (weightedStep u) n.sqrt ha using 1
      ring
    simp only [zero_mul,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (neg_nonpos.mpr (mul_nonneg (by norm_num) (energy_nonneg _))))
  have hs := sum_le_sum (s:=univ) (fun u (_ : u ∈ univ) => he u)
  rw [← sum_mul,← mul_sum,← mul_sum,sum_sub_distrib,← sum_mul,← mul_sum] at hs
  exact (hs.trans (mul_le_mul_of_nonneg_right (bounded_paths n A) (pow_nonneg ha 3))).trans_eq
    (mul_assoc ..)

#print axioms carrier_average
end KiwiLean.R007.Switch
