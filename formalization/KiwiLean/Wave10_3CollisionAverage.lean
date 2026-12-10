import KiwiLean.Wave10_3Spread
import KiwiLean.Wave10_3Projection

/-! Wave 10.3: turn the projected-zero bounds for ordered pairs into the
exact collision density error used by the last two rows. -/
namespace KiwiLean.Wave10_3CollisionAverage
open Finset KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Spread KiwiLean.Wave10_3Projection

theorem projected_zero_controls_collision {V F Ω : Type*}
    [Fintype V] [DecidableEq V] [Field F] [DecidableEq F] [Fintype Ω]
    (g : Ω → Coeff V F) (mass : Ω → ℝ) (hm : ∑ ω, mass ω = 1) (γ : ℝ)
    (h : ∀ i j : V, i ≠ j →
      (∑ ω, if projectCoeff i j (g ω) = 0 then mass ω else 0) ≤ γ) :
    (∑ ω, mass ω * (coefficientCollisionCount (g ω) : ℝ)) ≤
      (Fintype.card V : ℝ) * (1 + (Fintype.card V - 1 : ℕ) * γ) := by
  classical
  have HC (ω : Ω) : (coefficientCollisionCount (g ω) : ℝ) =
      ∑ i : V, ∑ j : V, if mulVar (g ω) i = mulVar (g ω) j then (1:ℝ) else 0 := by
    unfold coefficientCollisionCount
    rw [← Fintype.sum_prod_type (fun z : V×V => if mulVar (g ω) z.1 = mulVar (g ω) z.2 then (1:ℝ) else 0)]
    simp
    congr 1
    ext z
    simp
  simp_rw [HC, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  have HE (i : V) :
      (∑ ω, ∑ j : V, if mulVar (g ω) i = mulVar (g ω) j then mass ω else 0) ≤
        1 + (Fintype.card V - 1 : ℕ) * γ := by
    rw [sum_comm]
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true, hm]
    have Hp (j : V) (hj : j ∈ (univ : Finset V).erase i) :
        (∑ ω, if mulVar (g ω) i = mulVar (g ω) j then mass ω else 0) ≤ γ := by
      simpa only [collision_iff_project_eq_zero (g _) (ne_of_mem_erase hj).symm] using
        h i j (ne_of_mem_erase hj).symm
    calc
      _ ≤ (∑ _j ∈ (univ : Finset V).erase i, γ) + 1 := add_le_add (sum_le_sum Hp) le_rfl
      _ = _ := by simp [nsmul_eq_mul,add_comm]
  calc
    _ ≤ ∑ _i : V, (1 + (Fintype.card V - 1 : ℕ) * γ) := sum_le_sum (fun i _ => HE i)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]

section MatrixLaws
variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem coefficientExpectation_sum {I : Type*} (laws : List (V → F → ℝ))
    (s : Finset I) (f : I → Coeff V F → ℝ) :
    coefficientExpectation laws (fun g => ∑ i ∈ s, f i g) =
      ∑ i ∈ s, coefficientExpectation laws (f i) := by
  induction laws generalizing f with
  | nil => rfl
  | cons w t ih =>
    simp only [coefficientExpectation]
    calc
      _ = ∑ x : V → F, (∏ i, w i (x i)) *
          ∑ i ∈ s, coefficientExpectation t (fun g => f i (mulForm g x)) :=
        sum_congr rfl (fun x _ => congrArg ((∏ i, w i (x i)) * ·) (ih _))
      _ = _ := by simp_rw [mul_sum]; exact sum_comm

omit [DecidableEq F] in
theorem coefficientExpectation_const (laws : List (V → F → ℝ))
    (h : ∀ w ∈ laws, ∀ i, ∑ x, w i x = 1) (c : ℝ) :
    coefficientExpectation laws (fun _ => c) = c := by
  induction laws with
  | nil => rfl
  | cons w t ih =>
    simp only [coefficientExpectation]
    have h₁ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [h₁, ← sum_mul]
    have h₂ : (∑ x : V → F, ∏ i, w i (x i)) = 1 := by
      simpa only [h w List.mem_cons_self,prod_const_one] using (Fintype.prod_sum (f:=w)).symm
    rw [h₂,one_mul]

/-- The expected collision count for actual independent matrix rows, with
each off-diagonal term the zero probability in one fewer variable. -/
theorem row_product_collision_bound (laws : List (V → F → ℝ))
    (h : ∀ w ∈ laws, ∀ i, ∑ x, w i x = 1) (γ : ℝ)
    (bound : ∀ i j : V, i ≠ j →
      coefficientExpectation (laws.map (projectedLaw i j))
        (fun g => if g = 0 then 1 else 0) ≤ γ) :
    coefficientExpectation laws (fun g => (coefficientCollisionCount g : ℝ)) ≤
      (Fintype.card V : ℝ) * (1 + (Fintype.card V - 1 : ℕ) * γ) := by
  classical
  have HC (g : Coeff V F) : (coefficientCollisionCount g : ℝ) =
      ∑ i : V, ∑ j : V, if mulVar g i = mulVar g j then (1:ℝ) else 0 := by
    unfold coefficientCollisionCount
    rw [← Fintype.sum_prod_type (fun z : V×V => if mulVar g z.1 = mulVar g z.2 then (1:ℝ) else 0)]
    simp
    congr 1
    ext z
    simp
  simp_rw [HC,coefficientExpectation_sum]
  have HE (i : V) :
      (∑ j : V, coefficientExpectation laws
          (fun g => if mulVar g i = mulVar g j then (1:ℝ) else 0)) ≤
        1 + (Fintype.card V - 1 : ℕ) * γ := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true,coefficientExpectation_const laws h]
    have Hp (j : V) (hj : j ∈ (univ : Finset V).erase i) :
        coefficientExpectation laws (fun g => if mulVar g i = mulVar g j then (1:ℝ) else 0) ≤ γ := by
      have hne := (ne_of_mem_erase hj).symm
      have E :
          (fun g : Coeff V F => if mulVar g i = mulVar g j then (1:ℝ) else 0) =
          fun g => if projectCoeff i j g = 0 then (1:ℝ) else 0 := by
        funext g
        simp [collision_iff_project_eq_zero g hne]
      rw [E]
      exact (project_coefficientExpectation hne laws (fun g => if g = 0 then 1 else 0)).le.trans
        (bound i j hne)
    calc
      _ ≤ (∑ _j ∈ (univ : Finset V).erase i, γ) + 1 := add_le_add (sum_le_sum Hp) le_rfl
      _ = _ := by simp [nsmul_eq_mul,add_comm]
  calc
    _ ≤ ∑ _i : V, (1 + (Fintype.card V - 1 : ℕ) * γ) := sum_le_sum (fun i _ => HE i)
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]

#print axioms row_product_collision_bound
end MatrixLaws
#print axioms projected_zero_controls_collision
end KiwiLean.Wave10_3CollisionAverage
