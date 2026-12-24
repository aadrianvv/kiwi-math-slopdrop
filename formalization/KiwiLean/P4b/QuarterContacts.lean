import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! One-sided and two-sided contact tests for the classical quarter
exponent. For a differentiable path I with derivative B, the outgoing
areas subtract the tangent at the stated origin a. -/
namespace KiwiLean.P4b.Quarter
open Real Set
noncomputable section

def back (B I : ℝ → ℝ) (a s : ℝ) := I (a-s) - I a + s*B a
def forth (B I : ℝ → ℝ) (a s : ℝ) := I (a+s) - I a - s*B a

def sites (N : ℕ) := Finset.Icc (2*N) (4*N)

def integerTest (N : ℕ) (J : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 2*N → J j ≤ -(j:ℝ)

def centralTest (N : ℕ) (J : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (N:ℝ) (3*N), J t ≤ -(2*√N)*t

def sideTest (N : ℕ) (M : ℝ) (J : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0:ℝ) (N:ℝ), J t ≤ (4*M)*(1+t)

def success (B I : ℝ → ℝ) (N k : ℕ) : Prop :=
  integerTest N (back B I k) ∧ integerTest N (forth B I k)

def central (B I : ℝ → ℝ) (N : ℕ) : Prop :=
  centralTest N (back B I (3*N)) ∧ centralTest N (forth B I (3*N))

def outer (B I : ℝ → ℝ) (N : ℕ) (M : ℝ) (k : ℕ) : Prop :=
  sideTest N M (back B I (k-1)) ∧ sideTest N M (forth B I (k+2))

def localOK (B I : ℝ → ℝ) (a M : ℝ) : Prop :=
  |B (a+3)-B a| ≤ M ∧ ∀ x ∈ Icc a (a+3), ∀ y ∈ Icc a (a+3),
    |I x - I y - (x-y)*B a| ≤ M

@[simp] theorem card_sites (N : ℕ) : (sites N).card = 2*N+1 := by
  rw [sites,Nat.card_Icc]
  omega

theorem mem_sites {k N : ℕ} (h : k ∈ sites N) :
    2*(N:ℝ) ≤ k ∧ (k:ℝ) ≤ 4*N := by
  rw [sites,Finset.mem_Icc] at h
  exact_mod_cast h

end
end KiwiLean.P4b.Quarter
