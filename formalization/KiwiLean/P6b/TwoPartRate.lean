import KiwiLean.P6b.SpreadRestore
import KiwiLean.P6b.TwoPartBurden
import KiwiLean.P6b.TwoPartInherited

/-! No independent rate or mismatch hypotheses are necessary for the
two independent classes. The low-volume alternative is negligible by a
single binomial term; otherwise all regularity conditions follow. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Spread Finset
open scoped Classical
noncomputable section

def pairMass (b : ℝ) (j : Bool) := if j then b else 1-b

theorem pair_weight {X : Type} [Fintype X] (f : X → Bool) :
    productWeight (fun j ↦ (colorPart f j).card) (Fintype.card X) =
    coreFraction (colorPart f false).card (colorPart f true).card := by
  have hs := pair_color_size f
  rw [productWeight,Fintype.prod_bool,coreFraction,hs,mul_comm]

theorem binomial_lower {b : ℝ} (hb : 0 < b) (hb' : b < 1) (m j : ℕ) :
    Real.exp ((m:ℝ)*Real.log (1-b) + (j:ℝ)*Real.log b) ≤ coreFraction m j := by
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (sub_pos.mpr hb'),Real.exp_log hb,coreFraction_eq,
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _)))]
  have H := single_le_sum (s := range (m+j+1))
    (f := fun t ↦ (1-b)^t * b^(m+j-t) * (m+j).choose t)
    (fun t _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hb'.le) _)
      (pow_nonneg hb.le _)) (Nat.cast_nonneg _)) (mem_range.mpr (show m < m+j+1 by omega))
  rwa [← add_pow,sub_add_cancel,one_pow,Nat.add_sub_cancel_left] at H

theorem low_volume {b x τ : ℝ} (hb : 0 < b) (hb' : b < 1) (hx : 0 < x)
    (hτ : 0 < τ) :
    ∃ δ > 0, ∃ L : ℕ, ∀ m j : ℕ, L ≤ m+j → |(j:ℝ)/(m+j:ℕ) - b| ≤ δ →
      Real.exp (((m+j:ℕ):ℝ)*((∑ i, pairMass b i * Real.log (pairMass b i))-x)) ≤
        coreFraction m j * τ := by
  let R := Real.log b - Real.log (1-b)
  let δ := (x/2)/(1+|R|)
  have hδ : 0 < δ := by unfold δ; positivity
  have hR : δ*|R| ≤ x/2 := by
    have H : δ*(1+|R|) = x/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨L,hL⟩ := exists_nat_gt (-Real.log τ/(x/2))
  refine ⟨δ,hδ,L+1,?_⟩
  intro m j hn hj
  let n := m+j
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (show 0 < m+j by omega)
  have he : -Real.log τ ≤ n*(x/2) :=
    (div_le_iff₀ (half_pos hx)).mp (hL.le.trans (Nat.cast_le.mpr (show L ≤ m+j by omega)))
  have he' : |((j:ℝ)-n*b)*R| ≤ n*(x/2) := by
    have hh : |(j:ℝ)-n*b| ≤ n*δ := by
      have hh' : (j:ℝ)-n*b = ((j:ℝ)/n-b)*n := by field_simp
      rw [hh',abs_mul,abs_of_pos hn',mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_right hj hn'.le
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hR hn'.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (binomial_lower hb hb' m j) hτ.le)
  conv_rhs => rhs; rw [← Real.exp_log hτ]
  rw [← Real.exp_add,Real.exp_le_exp,Fintype.sum_bool]
  change ((m+j:ℕ):ℝ)*((b*Real.log b + (1-b)*Real.log (1-b))-x) ≤ _
  have hl := (abs_le.mp he').1
  unfold n R at hl
  unfold n at he
  push_cast at hl he ⊢
  linarith only [hl,he]

theorem independent_regular {X : Type} [Fintype X] [Nonempty X]
    (B : SimpleGraph X) (f : X → Bool) {b d x : ℝ}
    (hc : ∀ u v, f u = f v → ¬ B.Adj u v)
    (hm : |partMass f true-b| ≤ x)
    (he : ∀ u, ((crossMiss B f u).card:ℝ) ≤ min d (x^2) * Fintype.card X) :
    Regular B f (pairMass b) d x := by
  have hs := partMass_sum f
  rw [Fintype.sum_bool] at hs
  constructor
  · intro j
    cases j
    · change |partMass f false - (1-b)| ≤ x
      rw [show partMass f false - (1-b) = -(partMass f true-b) by linarith,abs_neg]
      exact hm
    · exact hm
  · exact fun u ↦ (he u).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  · let S := univ.filter (fun z : X × X ↦ f z.1 ≠ f z.2 ∧ ¬ B.Adj z.1 z.2)
    have hsub : differences B.Adj (fun u v ↦ f u ≠ f v) ⊆ S := by
      rintro ⟨u,v⟩ h
      have hbad : ¬(B.Adj u v ↔ f u ≠ f v) := mem_differences.mp h
      have hne : f u ≠ f v := fun hh ↦ hbad (iff_of_false (hc u v hh) (not_not.mpr hh))
      exact mem_filter.mpr ⟨mem_univ _,hne,fun hh ↦ hbad (iff_of_true hh hne)⟩
    have hcard : S.card = ∑ u, (crossMiss B f u).card := by
      simp only [crossMiss,S,card_filter,Fintype.sum_prod_type]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      by_cases h : f u ≠ f v ∧ ¬ B.Adj u v <;> simp [h]
    refine (Nat.cast_le.mpr ((card_le_card hsub).trans_eq hcard)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (s := univ) (fun u _ ↦ he u)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_comm (Fintype.card X:ℝ),mul_assoc,
      ← sq]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

#print axioms low_volume
#print axioms independent_regular
end
end KiwiLean.P6b.TwoPart
