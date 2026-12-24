import KiwiLean.R552.InitialBasis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # The finite triangular divided-difference transform -/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Initial

variable {D j r : ℕ}

def strand (D j r : ℕ) : ℝ := ∑ i ∈ range j, b D (i+1) r

def tailImage (D j r : ℕ) : ℝ :=
  D * strand D j r + ((D:ℝ)-j) * b D (j+1) r

def Divided (D : ℕ) (g v : ℕ → ℝ) : Prop :=
  ∀ r ≤ D, ((D:ℝ)+1-r) * (D*g D + v r) =
    ((D:ℝ)+1)*D*g D - (r:ℝ)*(↑(r-1):ℝ)*g (r-1)

lemma strand_succ (D j r : ℕ) :
    strand D (j+1) r = strand D j r + b D (j+1) r := by
  simp only [strand,sum_range_succ]

lemma strand_telescopes (hj : j ≤ D) (hr : r ≤ D) :
    ((D:ℝ)+1-r) * (1 + strand D j r) =
      (D:ℝ)+1 - ((D:ℝ)-j)*b D (j+1) r := by
  induction j with
  | zero =>
    have h := b_step (Nat.zero_le D) hr
    simp only [Nat.cast_zero,sub_zero,b_zero] at h
    simp [strand,h]
  | succ j ih =>
    rw [strand_succ]
    push_cast
    have h := b_step hj hr
    push_cast at h
    linear_combination ih (by omega) + h

lemma tailImage_divided (hj : j ≤ D) : Divided D (b D j) (tailImage D j) := by
  intro r hr
  have hp : (r:ℝ)*(↑(r-1):ℝ)*b D j (r-1) =
      ((r:ℝ)-1)*((r:ℝ)-j)*b D j r := by
    cases r with
    | zero =>
      cases j <;> simp
    | succ r =>
      have hh := b_pred D j (r+1)
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hh ⊢
      linear_combination r * hh
  rw [hp,b_last hj,tailImage]
  linear_combination D * (strand_telescopes hj hr) + (1-(r:ℝ)) * (b_step hj hr)

lemma tailImage_zero (D : ℕ) (hr : r ≤ D) : tailImage D 0 r = (r:ℝ) := by
  have h := b_step (Nat.zero_le D) hr
  simp only [Nat.cast_zero,sub_zero,b_zero,mul_one] at h
  simp [tailImage,strand,h]

lemma Divided.add {g f v w : ℕ → ℝ} (hg : Divided D g v) (hf : Divided D f w) :
    Divided D (fun r => g r + f r) (fun r => v r + w r) := by
  intro r hr
  linear_combination hg r hr + hf r hr

lemma Divided.scale {g v : ℕ → ℝ} (hg : Divided D g v) (c : ℝ) :
    Divided D (fun r => c*g r) (fun r => c*v r) := by
  intro r hr
  linear_combination c * hg r hr

#print axioms tailImage_divided
end KiwiLean.R552.Initial
