import KiwiLean.Wave10_3UniformRow
import KiwiLean.Wave10_3Failure

/-! Wave 10.3: recurrence for the actual independent-entry row model. -/
namespace KiwiLean.Wave10_3ActualRecurrence
open Finset Filter KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Spread
  KiwiLean.Wave10_3Projection KiwiLean.Wave10_3CollisionAverage
  KiwiLean.Wave10_3Failure KiwiLean.Wave10_3UniformRow
open scoped Topology

theorem expectation_collision_density {V F : Type*} [Fintype V] [DecidableEq V]
    [Fintype F] [Field F] [DecidableEq F] [Nonempty V]
    (laws : List (V → F → ℝ)) (wp : ∀ w ∈ laws, ∀ i, ∑ x, w i x = 1) (γ : ℝ)
    (bound : ∀ i j : V, i ≠ j → vanishMass (laws.map (projectedLaw i j)) ≤ γ) :
    coefficientExpectation laws coefficientCollisionDensity ≤
      ((1:ℝ) + (Fintype.card V-1 : ℕ)*γ)/(Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by
    change (0:ℝ) < (Fintype.card V:ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have H := row_product_collision_bound laws wp γ bound
  change _ ≤ n*(1+(Fintype.card V-1:ℕ)*γ) at H
  have E : coefficientExpectation laws coefficientCollisionDensity =
      (coefficientExpectation laws (fun g => (coefficientCollisionCount g:ℝ)))/n^2 := by
    unfold coefficientCollisionDensity
    simp_rw [div_eq_mul_inv,mul_comm (↑(coefficientCollisionCount _) : ℝ),expectation_mul]
    ring
  rw [E]
  refine (div_le_div_of_nonneg_right H (sq_nonneg _)).trans_eq ?_
  field_simp [hn.ne']
  ring

theorem row_vanish_recurrence
    (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : (2 : ZMod p) ≠ 0)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1)
    (a : ℝ) (ha : max (2/(p:ℝ)) η < a) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V], N ≤ Fintype.card V →
      ∀ (w : V → ZMod p → ℝ) (laws : List (V → ZMod p → ℝ)),
      laws.length+2 ≤ Fintype.card V →
      (∀ v ∈ w::laws, ∀ i x, 0 ≤ v i x) →
      (∀ v ∈ w::laws, ∀ i, ∑ x, v i x = 1) →
      (∀ v ∈ w::laws, ∀ i x, v i x ≤ η) →
      ∀ γ : ℝ, (∀ i j : V, i ≠ j → vanishMass (laws.map (projectedLaw i j)) ≤ γ) →
      vanishMass (w::laws) ≤
        a*((1:ℝ)+(Fintype.card V-1:ℕ)*γ)/(Fintype.card V:ℝ) +
          (1-a)*vanishMass laws + ε := by
  classical
  obtain ⟨N,HN⟩ := one_row_eventually_uniform.{u} p h2 η ηn η1 a ha ε ε0
  refine ⟨N,fun V _ _ _ hn w laws len wn wp wa γ bound => ?_⟩
  have a0 := le_trans (ηn.trans (le_max_right _ _)) ha.le
  have wn' (v) (hv : v ∈ laws) := wn v (List.mem_cons_of_mem _ hv)
  have wp' (v) (hv : v ∈ laws) := wp v (List.mem_cons_of_mem _ hv)
  have step (g : Coeff V (ZMod p)) (hom : homogeneous laws.length g) :
      vanishAfter g w ≤ a*coefficientCollisionDensity g +
        (1-a)*(if g=0 then (1:ℝ) else 0) + ε := by
    by_cases hz : g=0
    · subst g
      have mulZero (x : V → ZMod p) : mulForm (0 : Coeff V (ZMod p)) x = 0 := by
        ext S
        simp [mulForm,mulVar]
      have HW : (∑ x : V → ZMod p, ∏ i, w i (x i)) = 1 := by
        simpa only [wp w List.mem_cons_self,prod_const_one] using (Fintype.prod_sum (f:=w)).symm
      have HD : coefficientCollisionDensity (0 : Coeff V (ZMod p)) = 1 := by
        unfold coefficientCollisionDensity coefficientCollisionCount
        have hn0 : (Fintype.card V:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have MV (i : V) : mulVar (0 : Coeff V (ZMod p)) i = 0 := by
          ext S
          simp [mulVar]
        simp [MV,Fintype.card_prod,pow_two,hn0]
      simp only [vanishAfter,mulZero,ite_true,HW,HD]
      linarith
    · obtain ⟨S,hS⟩ : ∃ S : Finset V, g S ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      have HS : S.card = laws.length := by by_contra h; exact hS (hom S h)
      have HC : 1 < (univ \ S).card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,HS]
        omega
      obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp HC
      have H := HN V hn g S hS hij (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2
        w (wn w List.mem_cons_self) (wp w List.mem_cons_self) (wa w List.mem_cons_self)
      simpa only [vanishAfter,hz,ite_false,mul_zero,add_zero] using H
  rw [vanishMass_cons]
  refine (expectation_le_on_homogeneous laws wn' wp' _ _ step).trans ?_
  rw [expectation_add,expectation_add,expectation_mul,expectation_mul,coefficientExpectation_const laws wp']
  change a * coefficientExpectation laws coefficientCollisionDensity + (1-a)*vanishMass laws + ε ≤ _
  rw [mul_div_assoc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (expectation_collision_density laws wp' γ bound) a0) le_rfl) le_rfl

#print axioms row_vanish_recurrence
end KiwiLean.Wave10_3ActualRecurrence
