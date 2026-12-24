module

public import KiwiLean.R401.ColexRealizationShadow
public import KiwiLean.R401.CartesianColex
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# R401 §6: the real colex tail blocks

The tail consists of the exponents of u₂,u₃, …, omitting y and u₁.
Compare two monomials first by the colex order on their tails, then
by weight. Thus each tail is a consecutive block, with exactly one
term of each weight from the tail degree through D. The same facts
hold for the first and last tails of any finite prefix.
-/

namespace KiwiLean.R401.ColexTailBlock

open scoped BigOperators
open ColexShadow Monomial ColexRealizationShadow CartesianColex

noncomputable section

variable {v D : ℕ}

/-- Drop the two least letters y and u₁. -/
def tailExponent (w : Monomial (v+1) D) : Fin v → ℕ :=
  fun i => w.exponent i.succ.succ

/-- The number of u₂,u₃,… factors. -/
def tailDegree (a : Fin v → ℕ) : ℕ :=
  ∑ i, a i

theorem weight_eq_first_add_tail (w : Monomial (v+1) D) :
    w.weight = w.exponent (0 : Fin (v+1)).succ + tailDegree (tailExponent w) := by
  have count := dehomExponent_degree w
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_succ] at count
  exact count.symm

theorem tailDegree_le_weight (w : Monomial (v+1) D) : tailDegree (tailExponent w) ≤ w.weight := by
  rw [weight_eq_first_add_tail]
  exact Nat.le_add_left _ _

theorem term_weight_le_degree (w : Monomial (v+1) D) : w.weight ≤ D := by
  simpa only [weight,Fintype.card_fin] using
    (Finset.card_le_univ (Finset.univ.filter (fun i => w.factor i ≠ 0)))

/-- In a fixed degree, the tail and the weight determine the two
missing exponents and hence the actual monomial. -/
theorem term_eq_of_tail_weight {a b : Monomial (v+1) D} (sameTail : tailExponent a = tailExponent b)
    (sameWeight : a.weight = b.weight) : a = b := by
  have first : a.exponent (0 : Fin (v+1)).succ = b.exponent (0 : Fin (v+1)).succ := by
    rw [weight_eq_first_add_tail a,weight_eq_first_add_tail b,sameTail] at sameWeight
    omega
  have allPositive : (fun j : Fin (v+1) => a.exponent j.succ) =
      (fun j : Fin (v+1) => b.exponent j.succ) := by
    funext j
    induction j using Fin.cases with
    | zero => exact first
    | succ j => exact congrFun sameTail j
  have totA := sum_exponent a
  have totB := sum_exponent b
  rw [Fin.sum_univ_succ, allPositive] at totA
  rw [Fin.sum_univ_succ] at totB
  have yEq : a.exponent 0 = b.exponent 0 := by omega
  apply eq_of_exponents_eq
  funext j
  induction j using Fin.cases with
  | zero => exact yEq
  | succ j => exact congrFun allPositive j

/-- Colex compares a shorter tail first and uses the dropped zeroth
coordinate only when the tails agree. -/
theorem colex_split_zero {n : ℕ} (a b : Fin (n+1) → ℕ) :
    toColex a < toColex b ↔
      toColex (a ∘ Fin.succ) < toColex (b ∘ Fin.succ) ∨
        (a ∘ Fin.succ = b ∘ Fin.succ ∧ a 0 < b 0) := by
  change Pi.Lex (fun x y : Fin (n+1) => y < x) (· < ·) a b ↔
    Pi.Lex (fun x y : Fin n => y < x) (· < ·) (a ∘ Fin.succ) (b ∘ Fin.succ) ∨ _
  constructor
  · rintro ⟨i,larger,diff⟩
    induction i using Fin.cases with
    | zero => exact Or.inr ⟨funext (fun j => larger j.succ (Fin.succ_pos _)),diff⟩
    | succ i => exact Or.inl ⟨i,fun j ij => larger j.succ (Fin.succ_lt_succ_iff.mpr ij),diff⟩
  · rintro (⟨i,larger,diff⟩ | ⟨same,first⟩)
    · refine ⟨i.succ,?_ ,diff⟩
      intro j ij
      induction j using Fin.cases with
      | zero => exact False.elim ((Fin.not_lt_zero _) ij)
      | succ j => exact larger j (Fin.succ_lt_succ_iff.mp ij)
    · refine ⟨0,?_,first⟩
      intro j pos
      induction j using Fin.cases with
      | zero => exact False.elim ((Fin.not_lt_zero _) pos)
      | succ j => exact congrFun same j

/-- Compare total-degree monomials by their actual colex tail, then
by weight. The y exponent cannot be the last differing coordinate
if all non-y exponents agree, because the total degree is fixed. -/
theorem term_lt_iff_tail_lt_or_weight {a b : Monomial (v+1) D} :
    a < b ↔ toColex (tailExponent a) < toColex (tailExponent b) ∨
      tailExponent a = tailExponent b ∧ a.weight < b.weight := by
  rw [lt_iff_colex_exponents,colex_split_zero,colex_split_zero]
  constructor
  · rintro ((tailLt | ⟨same,oneLt⟩) | ⟨positiveEq,yLt⟩)
    · exact Or.inl tailLt
    · right
      change tailExponent a = tailExponent b at same
      refine ⟨same,?_⟩
      rw [weight_eq_first_add_tail a,weight_eq_first_add_tail b,same]
      exact Nat.add_lt_add_right oneLt _
    · have tailEq : tailExponent a = tailExponent b :=
        funext (fun j => congrFun positiveEq j.succ)
      have sameWeight : a.weight = b.weight := by
        rw [weight_eq_first_add_tail a,weight_eq_first_add_tail b,tailEq,
          show a.exponent (0 : Fin (v+1)).succ = b.exponent (0 : Fin (v+1)).succ from congrFun positiveEq 0]
      have same := term_eq_of_tail_weight tailEq sameWeight
      subst b
      exact False.elim ((lt_irrefl _) yLt)
  · rintro (tailLt | ⟨same,weightLt⟩)
    · exact Or.inl (Or.inl tailLt)
    · refine Or.inl (Or.inr ⟨same,?_⟩)
      rw [weight_eq_first_add_tail a,weight_eq_first_add_tail b,same] at weightLt
      exact Nat.lt_of_add_lt_add_right weightLt

theorem tail_mono : Monotone (fun w : Monomial (v+1) D => toColex (tailExponent w)) := by
  intro a b ab
  rcases lt_or_eq_of_le ab with lt | rfl
  · rcases term_lt_iff_tail_lt_or_weight.mp lt with tail | ⟨same,_⟩
    · exact tail.le
    · change toColex (tailExponent a) ≤ toColex (tailExponent b)
      rw [same]
  · rfl

theorem term_le_of_same_tail_weight_le {a b : Monomial (v+1) D}
    (same : tailExponent a = tailExponent b) (ab : a.weight ≤ b.weight) : a ≤ b := by
  rcases lt_or_eq_of_le ab with lt | eq
  · exact (term_lt_iff_tail_lt_or_weight.mpr (Or.inr ⟨same,lt⟩)).le
  · exact (term_eq_of_tail_weight same eq).le

theorem same_tail_of_between {a b c : Monomial (v+1) D} (ab : a ≤ b) (bc : b ≤ c)
    (same : tailExponent a = tailExponent c) : tailExponent b = tailExponent a := by
  apply toColex.injective
  have lo := tail_mono ab
  have hi := tail_mono bc
  exact le_antisymm (hi.trans_eq (congrArg toColex same).symm) lo

/-- The unique term in this tail block of the given weight. -/
def fillTail (a : Fin v → ℕ) (r : ℕ) (low : tailDegree a ≤ r) (high : r ≤ D) :
    Monomial (v+1) D :=
  (exponentEquiv (v+1) D).symm
    ⟨Fin.cases (D-r) (Fin.cases (r-tailDegree a) a), by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      change D-r + ((r-tailDegree a)+tailDegree a) = D
      rw [Nat.sub_add_cancel low,Nat.sub_add_cancel high]⟩

theorem exponent_fillTail (a : Fin v → ℕ) (r : ℕ) (low : tailDegree a ≤ r) (high : r ≤ D)
    (i : Fin (v+2)) :
    (fillTail a r low high).exponent i = Fin.cases (D-r) (Fin.cases (r-tailDegree a) a) i := by
  change (exponentEquiv (v+1) D (fillTail a r low high)).val i = _
  rw [fillTail,Equiv.apply_symm_apply]

@[simp] theorem tailExponent_fillTail (a : Fin v → ℕ) (r : ℕ) (low : tailDegree a ≤ r) (high : r ≤ D) :
    tailExponent (fillTail a r low high) = a := by
  funext j
  rw [tailExponent,exponent_fillTail]
  rfl

@[simp] theorem weight_fillTail (a : Fin v → ℕ) (r : ℕ) (low : tailDegree a ≤ r) (high : r ≤ D) :
    (fillTail a r low high).weight = r := by
  rw [weight_eq_first_add_tail,tailExponent_fillTail,exponent_fillTail]
  exact Nat.sub_add_cancel low

/-- The terms of a fixed tail between two weight values are in
bijection with the actual integer weight interval. -/
def tailIntervalEquiv (a : Fin v → ℕ) {p r : ℕ} (tailFits : tailDegree a ≤ p) (rD : r ≤ D) :
    {w : Monomial (v+1) D // tailExponent w=a ∧ w.weight ∈ Finset.Icc p r} ≃
      ↥(Finset.Icc p r) where
  toFun w := ⟨w.val.weight,w.property.2⟩
  invFun k := ⟨fillTail a k.val (tailFits.trans (Finset.mem_Icc.mp k.property).1)
      ((Finset.mem_Icc.mp k.property).2.trans rD),by simp [k.property]⟩
  left_inv w := by
    apply Subtype.ext
    have wRange := Finset.mem_Icc.mp w.property.2
    change fillTail a w.val.weight (tailFits.trans wRange.1) (wRange.2.trans rD) = w.val
    apply term_eq_of_tail_weight
    · rw [tailExponent_fillTail,w.property.1]
    · rw [weight_fillTail]
  right_inv k := by
    apply Subtype.ext
    have kRange := Finset.mem_Icc.mp k.property
    exact weight_fillTail a k.val (tailFits.trans kRange.1) (kRange.2.trans rD)

end

end KiwiLean.R401.ColexTailBlock
