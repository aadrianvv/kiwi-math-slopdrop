import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators

/-! R404: elementary finite monotone transport on Boolean products.
This file proves the binary induction step by explicit nonnegative
coupling weights. The conditional probability of an open head is at
most the original p because the true suffix section is nested in the
false suffix section. -/

noncomputable section

open Set
open scoped Classical BigOperators

namespace KiwiLean.R404

section Weights

variable {α : Type*} [Fintype α]

def eventWeight (w : α → ℝ) (S : Set α) : ℝ :=
  ∑ x, if x ∈ S then w x else 0

/-- At a zero-mass event use the original weights for induction. Every
actual conditioning theorem below requires positive event weight. -/
def condWeight (w : α → ℝ) (S : Set α) (x : α) : ℝ :=
  if eventWeight w S = 0 then w x else if x ∈ S then w x / eventWeight w S else 0

theorem eventWeight_nonneg {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Set α) :
    0 ≤ eventWeight w S :=
  Finset.sum_nonneg fun x _ => by split_ifs; exacts [hw x,le_rfl]

theorem eventWeight_mono {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {S T : Set α} (h : S ⊆ T) :
    eventWeight w S ≤ eventWeight w T := by
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ S
  · simp [hx,h hx]
  · by_cases ht : x ∈ T <;> simp [hx,ht,hw]

theorem eventWeight_mul_condWeight {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    (S : Set α) (x : α) :
    eventWeight w S * condWeight w S x = if x ∈ S then w x else 0 := by
  by_cases hm : eventWeight w S = 0
  · have hb : (if x ∈ S then w x else 0) ≤ eventWeight w S := by
      unfold eventWeight
      exact Finset.single_le_sum (f := fun y => if y ∈ S then w y else 0)
        (fun y _ => by split_ifs; exacts [hw y,le_rfl]) (Finset.mem_univ x)
    have h₀ : (if x ∈ S then w x else 0) = 0 := by
      apply le_antisymm (hb.trans_eq hm)
      split_ifs; exacts [hw x,le_rfl]
    rw [hm,zero_mul,h₀]
  · by_cases hx : x ∈ S
    · simp [condWeight,hm,hx]
      field_simp
    · simp [condWeight,hm,hx]

/-- A nonnegative transport matrix with its exact row and column sums,
supported on the indicated relation old-to-new. -/
def WeightedCoupling (u v : α → ℝ) (R : α → α → Prop) : Prop :=
  ∃ q : α → α → ℝ,
    (∀ x y, 0 ≤ q x y) ∧ (∀ x, ∑ y, q x y = u x) ∧ (∀ y, ∑ x, q x y = v y) ∧
      ∀ x y, 0 < q x y → R x y

theorem weightedCoupling_refl {w : α → ℝ} (hw : ∀ x, 0 ≤ w x)
    {R : α → α → Prop} (hR : ∀ x, R x x) : WeightedCoupling w w R := by
  refine ⟨fun x y => if y = x then w x else 0,?_ ,?_ ,?_ ,?_⟩
  · intro x y
    change 0 ≤ (if y = x then w x else 0)
    split_ifs; exacts [hw x,le_rfl]
  · intro x
    simp
  · intro y
    simp
  · intro x y h
    by_cases he : y = x
    · simpa only [he] using hR x
    · simp [he] at h

def boolWeight (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1-p

def boolProductWeight (p : ℝ) (w : α → ℝ) (x : Bool × α) : ℝ :=
  boolWeight p x.1 * w x.2

def boolSection (S : Set (Bool × α)) (b : Bool) : Set α :=
  Prod.mk b ⁻¹' S

theorem boolProduct_eventWeight (p : ℝ) (w : α → ℝ) (S : Set (Bool × α)) :
    eventWeight (boolProductWeight p w) S =
      p * eventWeight w (boolSection S true) + (1-p) * eventWeight w (boolSection S false) := by
  unfold eventWeight
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro x _
  · change (if (true,x) ∈ S then p*w x else 0) =
      p * (if (true,x) ∈ S then w x else 0)
    split_ifs <;> ring
  · change (if (false,x) ∈ S then (1-p)*w x else 0) =
      (1-p) * (if (false,x) ∈ S then w x else 0)
    split_ifs <;> ring

def headTransport (p r : ℝ) : Bool → Bool → ℝ
  | true, true => r
  | true, false => p-r
  | false, true => 0
  | false, false => 1-p

theorem headTransport_nonneg {p r : ℝ} (hp : p ≤ 1) (hr : 0 ≤ r) (hrp : r ≤ p)
    (b b' : Bool) : 0 ≤ headTransport p r b b' := by
  cases b <;> cases b' <;> simp [headTransport, hr, sub_nonneg.mpr hrp, sub_nonneg.mpr hp]

theorem headTransport_row (p r : ℝ) (b : Bool) :
    (∑ b' : Bool, headTransport p r b b') = boolWeight p b := by
  cases b <;> simp [headTransport,boolWeight]

/-- Glue two suffix couplings, using a common monotone coupling of
the original and the conditioned first bit. -/
theorem weightedCoupling_bool_step {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {R : α → α → Prop} (hrefl : ∀ x, R x x)
    (S : Set (Bool × α)) (hnest : boolSection S true ⊆ boolSection S false)
    (htail : ∀ b : Bool, WeightedCoupling w (condWeight w (boolSection S b)) R) :
    WeightedCoupling (boolProductWeight p w) (condWeight (boolProductWeight p w) S)
      (fun x y => (y.1 = true → x.1 = true) ∧ R x.2 y.2) := by
  let u := boolProductWeight p w
  let m := eventWeight u S
  have hu (x) : 0 ≤ u x := mul_nonneg (by obtain ⟨b,a⟩ := x; cases b <;> simp [boolWeight,hp₀,sub_nonneg.mpr hp₁]) (hw x.2)
  by_cases hm0 : m = 0
  · have he : condWeight u S = u := by
      funext x
      change (if m = 0 then u x else if x ∈ S then u x/m else 0) = u x
      rw [ite_eq_left hm0]
    rw [he]
    exact weightedCoupling_refl hu (fun x => ⟨id,hrefl x.2⟩)
  have hm : 0 < m := lt_of_le_of_ne (eventWeight_nonneg hu S) (Ne.symm hm0)
  let t (b : Bool) := eventWeight w (boolSection S b)
  have ht (b) : 0 ≤ t b := eventWeight_nonneg hw _
  have htf : t true ≤ t false := eventWeight_mono hw hnest
  have he : m = p*t true+(1-p)*t false := boolProduct_eventWeight p w S
  let r := p*t true/m
  have hr : 0 ≤ r := div_nonneg (mul_nonneg hp₀ (ht true)) hm.le
  have htm : t true ≤ m := by
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr htf)]
  have hrp : r ≤ p :=
    (div_le_iff₀ hm).mpr (mul_le_mul_of_nonneg_left htm hp₀)
  choose q hq₀ hq_row hq_col hq_support using htail
  let Q (x y : Bool × α) := headTransport p r x.1 y.1 * q y.1 x.2 y.2
  refine ⟨Q,fun x y => mul_nonneg (headTransport_nonneg hp₁ hr hrp ..) (hq₀ _ _ _),?_,?_,?_⟩
  · intro x
    rw [Fintype.sum_prod_type]
    simp only [Q, ← Finset.mul_sum, hq_row, ← Finset.sum_mul,headTransport_row]
    rfl
  · intro y
    have hc (b : Bool) : (∑ a : Bool, headTransport p r a b) = boolWeight p b * t b / m := by
      rw [Fintype.sum_bool]
      cases b
      · simp only [headTransport,boolWeight]
        unfold r
        field_simp
        rw [he]
        ring
      · simp [headTransport,boolWeight,r]
    rw [Fintype.sum_prod_type]
    simp only [Q, ← Finset.mul_sum, hq_col, ← Finset.sum_mul, hc]
    calc
      _ = (boolWeight p y.1 / m) * (t y.1 * condWeight w (boolSection S y.1) y.2) := by ring
      _ = _ := by
        rw [eventWeight_mul_condWeight hw]
        have hy : y.2 ∈ boolSection S y.1 ↔ y ∈ S := Iff.rfl
        simp only [hy]
        change (boolWeight p y.1/m) * (if y ∈ S then w y.2 else 0) =
          if m = 0 then u y else if y ∈ S then u y/m else 0
        rw [ite_eq_right hm0]
        by_cases hs : y ∈ S
        · simp [hs,u,boolProductWeight] ; ring
        · simp [hs]
  · intro x y hxy
    have hh := (mul_pos_iff.mp hxy).resolve_right (fun h =>
      (not_lt_of_ge (headTransport_nonneg hp₁ hr hrp ..)) h.1)
    refine ⟨fun h => ?_, hq_support _ _ _ hh.2⟩
    rw [h] at hh
    cases hx : x.1
    · simp [headTransport,hx] at hh
    · rfl

end Weights

#print axioms weightedCoupling_bool_step

end KiwiLean.R404
