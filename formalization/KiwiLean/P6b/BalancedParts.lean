import Mathlib

/-! Exact lattice costs. All classes but the distinguished final
one are balanced, and the resulting collision sum is minimal even
among arbitrary relabellings of the other classes. -/
namespace KiwiLean.P6b.Spread
open Finset
noncomputable section

def even (t n : ℕ) (i : Fin t) : ℕ := n/t + if i.val < n%t then 1 else 0

def balanced (t n j : ℕ) : Fin (t+1) → ℕ :=
  Fin.snoc (even t (n-j)) j

def collision (t n j : ℕ) : ℕ :=
  ∑ i, (balanced t n j i)^2

def cost (t n j : ℕ) (x : ℝ) : ℕ :=
  ⌈((collision t n j:ℝ)-x*(n:ℝ)^2)/2⌉₊

variable {t n j : ℕ} {x : ℝ}

theorem even_sum (ht : 0 < t) (n : ℕ) : ∑ i, even t n i = n := by
  let r : Fin t := ⟨n%t,Nat.mod_lt _ ht⟩
  have he : (∑ i : Fin t, if i.val < n%t then 1 else 0 : ℕ) = n%t := by
    change (∑ i : Fin t, if i < r then 1 else 0 : ℕ) = _
    rw [sum_boole,Nat.cast_id,show univ.filter (· < r) = Iio r by ext; simp]
    simp [r]
  unfold even
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,he]
  exact Nat.div_add_mod _ _

theorem balanced_sum (ht : 0 < t) (hj : j ≤ n) : ∑ i, balanced t n j i = n := by
  rw [Fin.sum_univ_castSucc]
  simp only [balanced,Fin.snoc_castSucc,Fin.snoc_last,even_sum ht,Nat.sub_add_cancel hj]

private theorem tangent (q m : ℕ) : (2*q+1)*m ≤ m^2+q*(q+1) := by
  have H : ((2:ℤ)*q+1)*m ≤ (m:ℤ)^2+(q:ℤ)*(q+1) := by
    rcases le_or_gt m q with h|h
    · have h' : (m:ℤ) ≤ q := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ (q:ℤ)+1-m by omega)]
    · have h' : (q:ℤ) < m := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr h'.le) (show 0 ≤ (m:ℤ)-q-1 by omega)]
  exact_mod_cast H

theorem even_collision {I : Type} (A : Finset I) (ht : 0 < t) (hI : A.card = t)
    (m : I → ℕ) (hs : ∑ i ∈ A, m i = n) :
    ∑ i, (even t n i)^2 ≤ ∑ i ∈ A, (m i)^2 := by
  let q := n/t
  have he (i : Fin t) : (even t n i)^2 + q*(q+1) = (2*q+1)*even t n i := by
    unfold even q
    split <;> ring
  have h₁ : ∑ i, ((even t n i)^2 + q*(q+1)) = ∑ i, (2*q+1)*even t n i :=
    sum_congr rfl fun i _ ↦ he i
  have h₂ := sum_le_sum (s := A) (fun i _ ↦ tangent q (m i))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← mul_sum,even_sum ht] at h₁
  rw [sum_add_distrib,sum_const,hI,smul_eq_mul,← mul_sum,hs] at h₂
  exact Nat.le_of_add_le_add_right (h₁.trans_le h₂)

theorem balanced_min {I : Type} [Fintype I] (ht : 0 < t)
    (hI : Fintype.card I = t+1) (m : I → ℕ) (hs : ∑ i, m i = n) (i₀ : I) :
    collision t n (m i₀) ≤ ∑ i, (m i)^2 := by
  classical
  let A := univ.erase i₀
  have hA : A.card = t := by simp [A,card_erase_of_mem,hI]
  have hsum : ∑ i ∈ A, m i = n-m i₀ := by
    have hh : (∑ i ∈ A, m i) + m i₀ = n := (sum_erase_add _ _ (mem_univ i₀)).trans hs
    omega
  have h := even_collision A ht hA m hsum
  rw [collision,Fin.sum_univ_castSucc,← sum_erase_add _ (fun i ↦ (m i)^2) (mem_univ i₀)]
  simpa only [balanced,Fin.snoc_castSucc,Fin.snoc_last] using Nat.add_le_add_right h ((m i₀)^2)

theorem cost_le_iff {k : ℕ} :
    cost t n j x ≤ k ↔ (collision t n j:ℝ) ≤ x*(n:ℝ)^2 + 2*k := by
  rw [cost,Nat.ceil_le]
  constructor <;> intro h <;> linarith

theorem cost_fits : (collision t n j:ℝ) ≤ x*(n:ℝ)^2 + 2*cost t n j x :=
  cost_le_iff.mp le_rfl

#print axioms balanced_min
#print axioms cost_le_iff
end
end KiwiLean.P6b.Spread
