import KiwiLean.R412.CoherentQuotient
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# R412 §5: the wrap-around estimate for profiles

Two points of the same base edge need not be represented on the same
lifted edge in the minimizing chart. The chart either compares them
directly or compares each to one endpoint. If the endpoint names
differ, the normalized sum only has a circular bound. Below the
half-period threshold we recover the individual profile estimate (7).
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412

/-- One oriented net, with its common minimum and maximum endpoints. -/
structure Net (X J : Type*) where
  beta : J → X → ℝ
  left : X
  right : X
  norm : ℝ
  norm_ge : 1 ≤ norm
  lo : ∀ j x, beta j left ≤ beta j x
  hi : ∀ j x, beta j x ≤ beta j right

namespace Net

variable {X J : Type*} [Fintype J] (N : Net X J)

def gamma (x : X) := (∑ j, (N.beta j x - N.beta j N.left)) / N.norm

def period := N.gamma N.right

omit [Fintype J] in
theorem norm_pos : 0 < N.norm := zero_lt_one.trans_le N.norm_ge

@[simp] theorem gamma_left : N.gamma N.left = 0 := by simp [gamma]

theorem gamma_nonneg (x : X) : 0 ≤ N.gamma x :=
  div_nonneg (sum_nonneg fun j _ => sub_nonneg.mpr (N.lo j x)) N.norm_pos.le

theorem gamma_le (x : X) : N.gamma x ≤ N.period :=
  div_le_div_of_nonneg_right (sum_le_sum fun j _ => sub_le_sub (N.hi j x) le_rfl)
    N.norm_pos.le

theorem beta_range (x y : X) (j : J) :
    |N.beta j x - N.beta j y| ≤ N.norm * N.period := by
  have hh : N.beta j N.right - N.beta j N.left ≤ N.norm * N.period := by
    unfold period gamma
    rw [mul_div_cancel₀ _ N.norm_pos.ne']
    exact single_le_sum (f := fun i => N.beta i N.right - N.beta i N.left)
      (fun i _ => sub_nonneg.mpr (N.lo i _)) (mem_univ j)
  exact abs_sub_le_iff.mpr ⟨(sub_le_sub (N.hi j x) (N.lo j y)).trans hh,
    (sub_le_sub (N.hi j y) (N.lo j x)).trans hh⟩

theorem constant_of_period_zero (hz : N.period = 0) (j : J) (x y : X) :
    N.beta j x = N.beta j y := by
  have h := N.beta_range x y j
  rw [hz,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

def direct (x y : X) (t : ℝ) : Prop :=
  |N.gamma x - N.gamma y| ≤ t ∧ ∀ j, |N.beta j x - N.beta j y| ≤ t

/-- The two contributions in the different-copy case are both
charged to the same chart budget t. -/
def comparison (x y : X) (t : ℝ) : Prop :=
  N.direct x y t ∨
  ∃ p q, (p = N.left ∨ p = N.right) ∧ (q = N.left ∨ q = N.right) ∧
    |N.gamma x - N.gamma p| + |N.gamma y - N.gamma q| ≤ t ∧
    ∀ j, |N.beta j x - N.beta j p| + |N.beta j y - N.beta j q| ≤ t

private theorem abs_via {a b c t : ℝ} (h : |a - c| + |b - c| ≤ t) : |a - b| ≤ t := by
  rw [abs_sub_comm b c] at h
  exact (abs_sub_le a c b).trans h

theorem comparison_cases {x y : X} {t : ℝ} (h : N.comparison x y t) :
    N.direct x y t ∨ N.period - |N.gamma x - N.gamma y| ≤ t := by
  rcases h with h | ⟨p,q,hp,hq,h₁,h₂⟩
  · exact Or.inl h
  by_cases he : p = q
  · subst q
    exact Or.inl ⟨abs_via h₁,fun j => abs_via (h₂ j)⟩
  right
  have hd : |N.gamma p - N.gamma q| = N.period := by
    have := N.gamma_nonneg N.right
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · contradiction
    · rw [gamma_left,zero_sub,abs_neg,abs_of_nonneg this]; rfl
    · rw [gamma_left,sub_zero,abs_of_nonneg this]; rfl
    · contradiction
  have h₃ := abs_sub_le (N.gamma p) (N.gamma x) (N.gamma q)
  have h₄ := abs_sub_le (N.gamma x) (N.gamma y) (N.gamma q)
  rw [abs_sub_comm (N.gamma p) (N.gamma x)] at h₃
  linarith

theorem circular {x y : X} {t : ℝ} (h : N.comparison x y t) :
    min |N.gamma x - N.gamma y| (N.period - |N.gamma x - N.gamma y|) ≤ t := by
  rcases N.comparison_cases h with hd|hw
  · exact min_le_of_left_le hd.1
  · exact min_le_of_right_le hw

/-- Equation (7) with t = b·π. The normalized sum itself obeys the
sharper t bound on nonwrapping pairs. -/
theorem profile_seven {x y : X} {t : ℝ} (h : N.comparison x y t)
    (hs : |N.gamma x - N.gamma y| ≤ N.period / 2) :
    |N.gamma x - N.gamma y| ≤ t ∧ ∀ j, |N.beta j x - N.beta j y| ≤ 2*N.norm*t := by
  rcases N.comparison_cases h with hd|hw
  · refine ⟨hd.1,fun j => (hd.2 j).trans ?_⟩
    have ht := (abs_nonneg _).trans hd.1
    nlinarith [N.norm_ge]
  · have hp : N.period ≤ 2*t := by linarith
    refine ⟨by linarith,fun j => (N.beta_range x y j).trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hp N.norm_pos.le]

end Net

end KiwiLean.R412
