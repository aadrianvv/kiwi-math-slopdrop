import KiwiLean.Wave10_3CollisionAverage
import KiwiLean.Wave10_3OneRow
import Mathlib.Tactic.FieldSimp

/-! Wave 10.3: geometric first-failure estimate for the actual row process. -/
namespace KiwiLean.Wave10_3Failure
open Finset KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Projection
  KiwiLean.Wave10_3CollisionAverage KiwiLean.Wave10_3OneRow

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [Field F] [DecidableEq F]

def homogeneous (d : ℕ) (g : Coeff V F) : Prop :=
  ∀ S : Finset V, S.card ≠ d → g S = 0

omit [Fintype F] [DecidableEq F] in
theorem homogeneous_mulForm {d : ℕ} {g : Coeff V F} (hg : homogeneous d g) (a : V → F) :
    homogeneous (d+1) (mulForm g a) := by
  intro S hs
  unfold mulForm
  simp only [Finset.sum_apply,Pi.smul_apply]
  apply sum_eq_zero
  intro i _
  unfold mulVar
  by_cases h : i ∈ S
  · have hc := card_erase_of_mem h
    have hp : 0 < S.card := card_pos.mpr ⟨i,h⟩
    have hv : (S.erase i).card ≠ d := by omega
    rw [ite_eq_left h,hg (S.erase i) hv,smul_zero]
  · rw [ite_eq_right h,smul_zero]

omit [DecidableEq F] in
theorem expectation_le_on_homogeneous (laws : List (V → F → ℝ))
    (wn : ∀ w ∈ laws, ∀ i x, 0 ≤ w i x) (wp : ∀ w ∈ laws, ∀ i, ∑ x, w i x = 1)
    (φ ψ : Coeff V F → ℝ) (H : ∀ g, homogeneous laws.length g → φ g ≤ ψ g) :
    coefficientExpectation laws φ ≤ coefficientExpectation laws ψ := by
  induction laws generalizing φ ψ with
  | nil =>
    apply H
    intro S h
    simp [constantOne, show S ≠ ∅ from fun e => h (by simp [e])]
  | cons w t ih =>
    simp only [coefficientExpectation]
    apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => wn w (by simp) i (a i)))
    apply ih (fun v hv => wn v (List.mem_cons_of_mem _ hv)) (fun v hv => wp v (List.mem_cons_of_mem _ hv))
    intro g hg
    exact H _ (homogeneous_mulForm hg a)

omit [DecidableEq F] in
theorem expectation_mul (laws : List (V → F → ℝ)) (c : ℝ) (φ : Coeff V F → ℝ) :
    coefficientExpectation laws (fun g => c*φ g) = c*coefficientExpectation laws φ := by
  induction laws generalizing φ with
  | nil => rfl
  | cons w t ih =>
    simp only [coefficientExpectation,ih,mul_sum]
    apply sum_congr rfl
    intro a _
    ring

omit [DecidableEq F] in
theorem expectation_add (laws : List (V → F → ℝ)) (φ ψ : Coeff V F → ℝ) :
    coefficientExpectation laws (fun g => φ g + ψ g) =
      coefficientExpectation laws φ + coefficientExpectation laws ψ := by
  induction laws generalizing φ ψ with
  | nil => rfl
  | cons w t ih => simp only [coefficientExpectation,ih,mul_add,sum_add_distrib]

noncomputable def vanishMass (laws : List (V → F → ℝ)) : ℝ :=
  coefficientExpectation laws (fun g => if g = 0 then 1 else 0)

noncomputable def vanishAfter (g : Coeff V F) (w : V → F → ℝ) : ℝ :=
  ∑ x : V → F, if mulForm g x = 0 then ∏ i, w i (x i) else 0

/-- Average a one-row estimate over the previous product. -/
theorem vanishMass_cons (w : V → F → ℝ) (laws : List (V → F → ℝ)) :
    vanishMass (w :: laws) = coefficientExpectation laws (fun g => vanishAfter g w) := by
  classical
  unfold vanishMass vanishAfter
  simp only [coefficientExpectation]
  simp_rw [← expectation_mul]
  rw [← coefficientExpectation_sum]
  apply congrArg (coefficientExpectation laws)
  funext g
  apply sum_congr rfl
  intro x _
  by_cases hx : mulForm g x = 0 <;> simp [hx]

/-- First-failure bound with the actual dependent sequence of coefficient
states. Row laws may vary arbitrarily subject to the common atom cap. -/
theorem vanishMass_geometric (laws : List (V → F → ℝ)) (hL : laws.length ≤ Fintype.card V)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1)
    (wn : ∀ w ∈ laws, ∀ i x, 0 ≤ w i x) (wp : ∀ w ∈ laws, ∀ i, ∑ x, w i x = 1)
    (wa : ∀ w ∈ laws, ∀ i x, w i x ≤ η) :
    vanishMass laws ≤ η^(Fintype.card V - laws.length + 1)/(1-η) := by
  classical
  induction laws with
  | nil =>
    have H : (constantOne : Coeff V F) ≠ 0 := by
      intro h
      have hh := congrFun h ∅
      simp [constantOne] at hh
    simp only [vanishMass,coefficientExpectation,H,ite_false,List.length_nil]
    positivity
  | cons w t ih =>
    have Hlen : t.length+1 ≤ Fintype.card V := hL
    have wn' : ∀ v ∈ t, ∀ i x, 0 ≤ v i x := fun v hv => wn v (List.mem_cons_of_mem _ hv)
    have wp' : ∀ v ∈ t, ∀ i, ∑ x, v i x = 1 := fun v hv => wp v (List.mem_cons_of_mem _ hv)
    have wa' : ∀ v ∈ t, ∀ i x, v i x ≤ η := fun v hv => wa v (List.mem_cons_of_mem _ hv)
    have step : ∀ g : Coeff V F, homogeneous t.length g →
        vanishAfter g w ≤ (if g=0 then (1:ℝ) else 0) + η^(Fintype.card V-t.length) := by
      intro g hg
      by_cases hg0 : g = 0
      · subst g
        have mulZero (a : V → F) : mulForm (0 : Coeff V F) a = 0 := by
          ext S
          simp [mulForm,mulVar]
        have HW : (∑ x : V → F, ∏ i, w i (x i)) = 1 := by
          simpa only [wp w List.mem_cons_self,prod_const_one] using (Fintype.prod_sum (f:=w)).symm
        simp only [vanishAfter,mulZero,ite_true,HW]
        linarith [pow_nonneg ηn (Fintype.card V-t.length)]
      · obtain ⟨S,hs⟩ : ∃ S : Finset V, g S ≠ 0 := by
          by_contra! h
          exact hg0 (funext h)
        have hc : S.card = t.length := by by_contra h; exact hs (hg S h)
        simpa [hg0,hc,vanishAfter] using
          one_row_vanishing_from_monomial g S hs w (wn w List.mem_cons_self)
            (wp w List.mem_cons_self) η ηn η1.le (wa w List.mem_cons_self)
    rw [vanishMass_cons]
    refine (expectation_le_on_homogeneous t wn' wp' _ _ step).trans ?_
    rw [expectation_add,coefficientExpectation_const t wp']
    change vanishMass t + η^(Fintype.card V-t.length) ≤ _
    have HI := ih (by omega) wn' wp' wa'
    have hpow : Fintype.card V-(w::t).length+1 = Fintype.card V-t.length := by
      simp only [List.length_cons]; omega
    rw [hpow]
    refine (add_le_add HI le_rfl).trans_eq ?_
    rw [pow_succ]
    field_simp;
    ring

#print axioms vanishMass_geometric
end KiwiLean.Wave10_3Failure
