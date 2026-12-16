import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# R412, LINE-POWER §1: deterministic multiplicative weights

Use integer weights, multiplying by n+d in each round rather than
1+d/n. The common scaling has no effect on the oracle's demand bound.
Thus the update itself needs no rational normalization or real logs;
logarithms occur only in the proof of its approximation guarantee.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Stretch

variable {J : Type*} {n : ℕ} {B : ℝ} {oracle : (J → ℕ) → J → ℕ}

def weight (oracle : (J → ℕ) → J → ℕ) (n : ℕ) : ℕ → J → ℕ
  | 0, _ => 1
  | t+1, j => weight oracle n t j * (n + oracle (weight oracle n t) j)

theorem weight_pos (oracle : (J → ℕ) → J → ℕ) (hn : 0 < n) (t : ℕ) (j : J) :
    0 < weight oracle n t j := by
  induction t with
  | zero => exact Nat.one_pos
  | succ t ih => rw [weight]; exact Nat.mul_pos ih (by omega)

theorem weight_bound (hn : 0 < n) (hc : ∀ w, (∀ j, 0 < w j) → ∀ j, oracle w j ≤ n)
    (t : ℕ) (j : J) : weight oracle n t j ≤ (2*n)^t := by
  induction t with
  | zero => simp [weight]
  | succ t ih =>
    rw [weight,pow_succ]
    have hh := hc _ (weight_pos oracle hn t) j
    exact Nat.mul_le_mul ih (by omega)

private theorem lower_log {d n : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (hu : d ≤ n) :
    d ≤ 2*n*(Real.log (n+d) - Real.log n) := by
  have hp : 0 < n+d := by linarith
  rw [← Real.log_div hp.ne' hn.ne']
  have hh := Real.one_sub_inv_le_log_of_pos (div_pos hp hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*n))
  rw [inv_div]
  field_simp
  nlinarith

private theorem upper_log {b n : ℝ} (hn : 0 < n) (hb : 0 ≤ b) :
    2*n*(Real.log (n+b) - Real.log n) ≤ 2*b := by
  have hp : 0 < n+b := by linarith
  rw [← Real.log_div hp.ne' hn.ne']
  have hh := Real.log_le_sub_one_of_pos (div_pos hp hn)
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*n))
  field_simp
  linarith

variable [Fintype J]

/-- Demand oracle interface. This is a weighted bound, not an
edgewise bound; the latter is the conclusion of the reduction. -/
structure Oracle (oracle : (J → ℕ) → J → ℕ) (n : ℕ) (B : ℝ) : Prop where
  size : 0 < n
  nonneg : 0 ≤ B
  cap : ∀ w, (∀ j, 0 < w j) → ∀ j, oracle w j ≤ n
  total : ∀ w, (∀ j, 0 < w j) →
    ∑ j, (w j:ℝ)*oracle w j ≤ (∑ j, (w j:ℝ))*B

noncomputable def total (oracle : (J → ℕ) → J → ℕ) (n t : ℕ) : ℝ :=
  ∑ j, (weight oracle n t j : ℝ)

namespace Oracle

variable (h : Oracle oracle n B)

include h

theorem growth (t : ℕ) : Stretch.total oracle n (t+1) ≤ Stretch.total oracle n t * (n+B) := by
  have hh := h.total _ (weight_pos oracle h.size t)
  unfold Stretch.total
  simp only [weight,Nat.cast_mul,Nat.cast_add,mul_add,sum_add_distrib,← sum_mul]
  exact add_le_add le_rfl hh

theorem potential (j : J) (t : ℕ) :
    ∑ s ∈ range t, (oracle (weight oracle n s) j : ℝ) +
      2*n*(Real.log (Stretch.total oracle n t) - Real.log (weight oracle n t j)) ≤
      2*n*Real.log (Fintype.card J) + 2*B*t := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.size
  have hp (t : ℕ) (i : J) : (0:ℝ) < weight oracle n t i :=
    Nat.cast_pos.mpr (weight_pos oracle h.size t i)
  have ht (t : ℕ) : 0 < Stretch.total oracle n t :=
    sum_pos (fun i _ => hp t i) ⟨j,mem_univ _⟩
  induction t with
  | zero => simp [Stretch.total,weight]
  | succ t ih =>
    let d := oracle (weight oracle n t) j
    have hc : (d : ℝ) ≤ n := Nat.cast_le.mpr (h.cap _ (weight_pos oracle h.size t) j)
    have h₁ := lower_log hn (Nat.cast_nonneg d) hc
    have h₂ := upper_log hn h.nonneg
    have h₃ := Real.log_le_log (ht (t+1)) (h.growth t)
    have hb := h.nonneg
    rw [Real.log_mul (ht t).ne' (by positivity)] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*(n:ℝ))
    rw [sum_range_succ,weight,Nat.cast_mul,Nat.cast_add,
      Real.log_mul (hp t j).ne' (by positivity),Nat.cast_succ]
    unfold d at h₁
    linarith

theorem uniform (j : J) {N : ℕ} (hN : 0 < N) :
    ∑ s : Fin N, (oracle (weight oracle n s.val) j : ℝ) ≤
      N * (2*B + 2*n*Real.log (Fintype.card J)/N) := by
  have hw : (weight oracle n N j : ℝ) ≤ Stretch.total oracle n N :=
    single_le_sum (f := fun i => (weight oracle n N i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (mem_univ j)
  have hl := Real.log_le_log (Nat.cast_pos.mpr (weight_pos oracle h.size N j)) hw
  have h₀ := mul_nonneg (by positivity : 0 ≤ 2*(n:ℝ)) (sub_nonneg.mpr hl)
  rw [Fin.sum_univ_eq_sum_range (fun s => (oracle (weight oracle n s) j : ℝ)),mul_add,
    mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
  linarith [h.potential j N]

end Oracle
end KiwiLean.R412.Stretch
