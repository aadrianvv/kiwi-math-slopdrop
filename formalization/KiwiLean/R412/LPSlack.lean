import KiwiLean.R412.VertexBits
import KiwiLean.R412.ShortArithmetic
import KiwiLean.R412.LPNormalize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum

/-!
# R412: the exact threshold for LP feasibility

Introduce a common slack in [0,1] and divide the original unknowns
by two, so all feasible points have spare room inside the new box.
A basic optimum in this auxiliary system has the already proved
uniform denominator bound. A positive slack smaller than its reciprocal
therefore certifies exact feasibility, including for a flat polytope.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {ι : Type*} {m s : ℕ} (P : System ι m)

abbrev Row (ι : Type*) (m : ℕ) := ι ⊕ Fin (m+1) ⊕ Fin (m+1)

def unit (i : Fin m) : Point m := fun j => if i = j then 1 else 0
def pack (t : ℚ) (x : Point m) : Point (m+1) := Fin.cons t x
def tail (x : Point (m+1)) : Point m := fun i => x i.succ

lemma dot_pack (a : ℚ) (x : Point m) (y : Point (m+1)) :
    dot (pack a x) y = a*y 0 + dot x (tail y) := by
  simp [dot,pack,tail,Fin.sum_univ_succ]

lemma dot_unit (i : Fin m) (x : Point m) : dot (unit i) x = x i := by
  simp [unit,dot]

def slack : System (Row ι m) (m+1) where
  row
    | .inl i => pack (-1) (mult 2 (P.row i))
    | .inr (.inl j) => -unit j
    | .inr (.inr j) => unit j
  rhs
    | .inl i => P.rhs i
    | .inr (.inl j) => if j = 0 then 0 else 2
    | .inr (.inr j) => if j = 0 then 1 else 2

lemma slack_feasible (x : Point (m+1)) :
    (slack P).feasible x ↔
      (∀ i, 2 * dot (P.row i) (tail x) ≤ P.rhs i + x 0) ∧
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ ∀ j, |tail x j| ≤ 2 := by
  have hn (i : Fin (m+1)) : dot (-unit i) x = -x i := by
    rw [dot_swap,System.dot_neg,dot_swap,dot_unit]
  constructor
  · intro hx
    refine ⟨fun i => ?_,?_,?_,fun j => ?_⟩
    · have h := hx (.inl i)
      simp only [slack,dot_pack,dot_mult] at h
      linarith
    · simpa [slack,hn] using hx (.inr (.inl 0))
    · simpa [slack,dot_unit] using hx (.inr (.inr 0))
    exact abs_le.mpr ⟨by simpa [slack,hn,tail,neg_le] using hx (.inr (.inl j.succ)),
      by simpa [slack,dot_unit,tail] using hx (.inr (.inr j.succ))⟩
  rintro ⟨hp,hl,hu,ht⟩ (i|j|j)
  · simp only [slack,dot_pack,dot_mult]
    linarith [hp i]
  · cases j using Fin.cases with
    | zero => simpa [slack,hn] using hl
    | succ j => simpa [slack,hn,tail,neg_le] using (abs_le.mp (ht j)).1
  cases j using Fin.cases with
  | zero => simpa [slack,dot_unit] using hu
  | succ j => simpa [slack,dot_unit,tail] using (abs_le.mp (ht j)).2

lemma slack_box : (slack P).box := by
  intro x hx i
  obtain ⟨_,hl,hu,ht⟩ := (slack_feasible P x).mp hx
  cases i using Fin.cases with
  | zero => rw [abs_of_nonneg hl]; linarith
  | succ j => exact ht j

lemma unit_short (i j : Fin m) : Short s (unit i j) := by
  unfold unit
  split
  · exact Short.one
  · exact Short.zero

variable {P}

lemma slack_bits (h : P.bits s) : (slack P).bits (1+s+(1+s)) := by
  have ht : Short 1 2 := by simpa using Short.nat (b := 1) (n := 2) le_rfl
  have ht' := ht.mono (show 1 ≤ 1+s+(1+s) by omega)
  rintro (i|j|j)
  · refine ⟨(h i).1.mono (by omega),?_⟩
    intro k
    cases k using Fin.cases with
    | zero => simpa [slack,pack] using (Short.one (b := 1+s+(1+s))).neg
    | succ k => simpa [slack,pack,mult] using ht.times ((h i).2 k)
  · exact ⟨by dsimp [slack]; split; exact Short.zero; exact ht',
      fun k => (unit_short j k).neg⟩
  exact ⟨by dsimp [slack]; split; exact Short.one; exact ht',unit_short j⟩

def slackBits (m n s : ℕ) := vertexBits (m+1) (n+(m+1+(m+1))) (1+s+(1+s))

variable [Fintype ι]

theorem remove_slack (h : P.bits s) {x : Point (m+1)} (hx : (slack P).feasible x)
    (ht : x 0 ≤ margin (slackBits m (Fintype.card ι) s + 1)) :
    ∃ y, P.feasible y := by
  obtain ⟨z,hz,hb,hm⟩ := (slack_box P).basic_optimum hx (unit 0)
  have he := hb.encoded (slack_bits h)
  rw [show Fintype.card (Row ι m) = Fintype.card ι+(m+1+(m+1)) by
    simp [Row]] at he
  obtain ⟨d,hd,hd',hw⟩ := he
  obtain ⟨v,hv⟩ := hw 0
  have hu := hm _ hx
  rw [dot_unit,dot_unit] at hu
  obtain ⟨hp,hl,_⟩ := (slack_feasible P _).mp hz
  have hdq : (d:ℚ) ≤ 2^slackBits m (Fintype.card ι) s := by exact_mod_cast hd'
  have hc : (v:ℚ) ≤ 1/2 := by
    rw [← hv]
    refine (mul_le_mul (hu.trans ht) hdq (by positivity) (margin_pos _).le).trans_eq ?_
    rw [margin,pow_succ]
    field_simp
  have hv0 : v ≤ 0 := by
    have hh : (v:ℚ) < 1 := by linarith
    have hi : v < 1 := by exact_mod_cast hh
    omega
  have hz0 : z 0 ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (Nat.cast_pos.mpr hd)
    rw [hv]
    exact_mod_cast hv0
  refine ⟨mult 2 (tail z),fun i => ?_⟩
  rw [dot_swap,dot_mult,dot_swap]
  exact (hp i).trans (add_le_of_nonpos_right hz0)

#print axioms remove_slack
end KiwiLean.R412.Adaptive.ExactLP
