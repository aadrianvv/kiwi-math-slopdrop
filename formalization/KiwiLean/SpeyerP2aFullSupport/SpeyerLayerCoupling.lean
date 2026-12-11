module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators Classical
variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def layerMass {A I : Type*} [Fintype A] [DecidableEq I] (p : A → ℝ) (f : A → I) (i : I) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => f a = i), p a

omit [Fintype I] in
theorem layerMass_nonneg (p : A → ℝ) (f : A → I) (hp : ∀ a, 0 ≤ p a) (i : I) :
    0 ≤ layerMass p f i := Finset.sum_nonneg (fun a _ => hp a)

omit [Fintype I] in
theorem weight_le_mass (p : A → ℝ) (f : A → I) (hp : ∀ a, 0 ≤ p a) (a : A) :
    p a ≤ layerMass p f (f a) :=
  Finset.single_le_sum (fun b _ => hp b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)

theorem sum_conditioned_product (p : A → ℝ) (f : A → I) (v : I → ℝ)
    (hz : ∀ i, layerMass p f i = 0 → v i = 0) :
    (∑ a, p a / layerMass p f (f a) * v (f a)) = ∑ i, v i := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => f a = i), p a / layerMass p f i * v i := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = layerMass p f i / layerMass p f i * v i := by
      rw [← Finset.sum_mul,← Finset.sum_div]
      rfl
    _ = _ := by
      by_cases h : layerMass p f i = 0
      · simp [hz i h]
      · simp [h]

noncomputable def layerCouple (p : A → ℝ) (q : B → ℝ) (f : A → I) (g : B → J)
    (Q : I → J → ℝ) (a : A) (b : B) : ℝ :=
  (p a / layerMass p f (f a)) * (q b / layerMass q g (g b)) * Q (f a) (g b)

theorem layerCouple_rows (p : A → ℝ) (q : B → ℝ) (f : A → I) (g : B → J)
    (Q : I → J → ℝ) (hp : ∀ a, 0 ≤ p a) (hQ : ∀ i j, 0 ≤ Q i j)
    (hr : ∀ i, (∑ j, Q i j) = layerMass p f i)
    (hc : ∀ j, (∑ i, Q i j) = layerMass q g j) (a : A) :
    (∑ b, layerCouple p q f g Q a b) = p a := by
  classical
  have H (j) (hz : layerMass q g j = 0) : Q (f a) j = 0 := by
    have H := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hQ i j)
      (Finset.mem_univ (f a))
    rw [hc j,hz] at H
    exact le_antisymm H (hQ _ _)
  simp only [layerCouple, mul_assoc]
  rw [← Finset.mul_sum,sum_conditioned_product q g (Q (f a)) H,hr]
  by_cases h : layerMass p f (f a) = 0
  · have hh := weight_le_mass p f hp a
    rw [h] at hh
    simp [h,le_antisymm hh (hp a)]
  · exact div_mul_cancel₀ _ h

theorem layerCouple_cols (p : A → ℝ) (q : B → ℝ) (f : A → I) (g : B → J)
    (Q : I → J → ℝ) (hq : ∀ b, 0 ≤ q b) (hQ : ∀ i j, 0 ≤ Q i j)
    (hr : ∀ i, (∑ j, Q i j) = layerMass p f i)
    (hc : ∀ j, (∑ i, Q i j) = layerMass q g j) (b : B) :
    (∑ a, layerCouple p q f g Q a b) = q b := by
  rw [← layerCouple_rows q p g f (fun j i => Q i j) hq (fun j i => hQ i j) hc hr b]
  apply Finset.sum_congr rfl
  intro a _
  simp only [layerCouple]
  ring

#print axioms layerCouple_rows
#print axioms layerCouple_cols

def binaryTable (x y w : ℝ) : Bool → Bool → ℝ
  | false,false => 1-x-y+w
  | false,true => y-w
  | true,false => x-w
  | true,true => w

theorem binaryCoupling (p : A → ℝ) (q : B → ℝ) (f : A → Bool) (g : B → Bool)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ b, q b = 1)
    {w : ℝ} (hw : 0 ≤ w)
    (hwp : w ≤ layerMass p f true) (hwq : w ≤ layerMass q g true)
    (hwc : layerMass p f true + layerMass q g true ≤ 1 + w) :
    ∃ c : A → B → ℝ, (∀ a b, 0 ≤ c a b) ∧ (∀ a, ∑ b, c a b = p a) ∧
      (∀ b, ∑ a, c a b = q b) ∧
      ∀ a b, binaryTable (layerMass p f true) (layerMass q g true) w (f a) (g b) = 0 →
        c a b = 0 := by
  classical
  let x := layerMass p f true
  let y := layerMass q g true
  let Q := binaryTable x y w
  have hp0 : layerMass p f false = 1-x := by
    have H := Finset.sum_fiberwise Finset.univ f p
    have H' : (∑ i, layerMass p f i) = 1 := H.trans hp1
    rw [Fintype.univ_bool,Finset.sum_insert (by simp),Finset.sum_singleton] at H'
    change x + _ = _ at H'
    linarith
  have hq0 : layerMass q g false = 1-y := by
    have H := Finset.sum_fiberwise Finset.univ g q
    have H' : (∑ i, layerMass q g i) = 1 := H.trans hq1
    rw [Fintype.univ_bool,Finset.sum_insert (by simp),Finset.sum_singleton] at H'
    change y + _ = _ at H'
    linarith
  have hwp' : w ≤ x := hwp
  have hwq' : w ≤ y := hwq
  have hwc' : x+y ≤ 1+w := hwc
  have hQ (i j) : 0 ≤ Q i j := by cases i <;> cases j <;> dsimp [Q,binaryTable] <;> linarith
  have hr (i : Bool) : (∑ j, Q i j) = layerMass p f i := by
    rw [Fintype.univ_bool,Finset.sum_insert (by simp),Finset.sum_singleton]
    cases i
    · rw [hp0]; simp only [Q,binaryTable]; ring
    · change Q true true + Q true false = x
      simp only [Q,binaryTable]; ring
  have hc (j : Bool) : (∑ i, Q i j) = layerMass q g j := by
    rw [Fintype.univ_bool,Finset.sum_insert (by simp),Finset.sum_singleton]
    cases j
    · rw [hq0]; simp only [Q,binaryTable]; ring
    · change Q true true + Q false true = y
      simp only [Q,binaryTable]; ring
  refine ⟨layerCouple p q f g Q,?_,layerCouple_rows p q f g Q hp hQ hr hc,
    layerCouple_cols p q f g Q hq hQ hr hc,?_⟩
  · intro a b
    exact mul_nonneg (mul_nonneg (div_nonneg (hp _) (layerMass_nonneg p f hp _))
      (div_nonneg (hq _) (layerMass_nonneg q g hq _))) (hQ _ _)
  · intro a b hab
    change Q (f a) (g b) = 0 at hab
    simp [layerCouple,hab]

#print axioms binaryCoupling
end KiwiLean.Speyer.Structure
