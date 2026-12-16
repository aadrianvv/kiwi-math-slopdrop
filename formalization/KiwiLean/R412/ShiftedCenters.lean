import KiwiLean.R412.StarCharts
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators

/-!
# R412, POLYLOG §3: a finite padded-partition trial

One trial attaches a binary word of M+5 bits to each center. A word
smaller than 16 makes the trial invalid; valid words have leading-zero
count at most M. Zero is capped with the other invalid words. We still
define the winning partition on every draw for counting purposes.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Shifts

variable {X : Type*} {M : ℕ}

abbrev Word (M : ℕ) := Fin (2^(M+5))
abbrev Trial (X : Type*) (M : ℕ) := X → Word M

def level (u : Word M) := M+4 - Nat.log 2 u.val

def valid (u : Trial X M) : Prop := ∀ b, 16 ≤ (u b).val

theorem level_le {u : Trial X M} (h : valid u) (b : X) : level (u b) ≤ M := by
  have hh : 4 ≤ Nat.log 2 (u b).val := Nat.le_log_of_pow_le (by decide) (h b)
  unfold level
  omega

variable [Fintype X] (D : PseudoMetricSpace X) (p : ℝ)

def score (u : Trial X M) (x b : X) := p * level (u b) - pdist D x b

def winner (u : Trial X M) (x : X) :=
  (exists_max_image univ (score D p u x) ⟨x,mem_univ _⟩).choose

theorem winner_max (u : Trial X M) (x b : X) :
    score D p u x b ≤ score D p u x (winner D p u x) :=
  (exists_max_image univ (score D p u x) ⟨x,mem_univ _⟩).choose_spec.2 b (mem_univ _)

/-- The selected center is certainly among these contenders wherever
the same p-ball is sampled. -/
def near (u : Trial X M) (x : X) :=
  univ.filter fun b => ∀ c, score D p u x c ≤ score D p u x b + 2*p

def colors (u : Trial X M) (x : X) :=
  (univ.filter fun y => pdist D x y ≤ p).image (winner D p u)

def padded (u : Trial X M) (x : X) :=
  ∀ y, pdist D x y ≤ p → winner D p u y = winner D p u x

theorem colors_subset (u : Trial X M) (x : X) : colors D p u x ⊆ near D p u x := by
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hd := (mem_filter.mp hy).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro c
  have hw := winner_max D p u y c
  have ht := pdist_tri D y x c
  rw [pdist_sym D y x] at ht
  unfold score at hw ⊢
  linarith [pdist_tri D x y (winner D p u y)]

theorem winner_distance (hp : 0 ≤ p) {u : Trial X M} (h : valid u) (x : X) :
    pdist D x (winner D p u x) ≤ p*M := by
  have hw := winner_max D p u x x
  have hl : (level (u (winner D p u x)) : ℝ) ≤ M := by exact_mod_cast level_le h _
  unfold score at hw
  rw [pdist_zero] at hw
  linarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) (level (u x))),
    mul_le_mul_of_nonneg_left hl hp]

theorem diameter (hp : 0 ≤ p) {u : Trial X M} (h : valid u) {x y : X}
    (he : winner D p u x = winner D p u y) : pdist D x y ≤ 2*p*M := by
  have hh := pdist_tri D x (winner D p u x) y
  rw [pdist_sym D (winner D p u x) y,he] at hh
  have hx := winner_distance D p hp h x
  rw [he] at hx
  linarith [winner_distance D p hp h y]

theorem margin_pads (hp : 0 < p) {u : Trial X M} {x b : X}
    (h : ∀ c, c ≠ b → score D p u x c + 2*p < score D p u x b) :
    padded D p u x ∧ winner D p u x = b := by
  have hh (y : X) (hy : pdist D x y ≤ p) : winner D p u y = b := by
    by_contra hn
    have hc := h _ hn
    have hw := winner_max D p u y b
    have ht := pdist_tri D y x b
    rw [pdist_sym D y x] at ht
    unfold score at hc hw
    linarith [pdist_tri D x y (winner D p u y)]
  have he := hh x (by rw [pdist_zero]; exact hp.le)
  exact ⟨fun y hy => (hh y hy).trans he.symm,he⟩

end KiwiLean.R412.Shifts
