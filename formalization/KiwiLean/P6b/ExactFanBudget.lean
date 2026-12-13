import KiwiLean.P6b.ExactFanSplit
import KiwiLean.P6b.ExactStarEnvelope
import KiwiLean.P6b.ExactUnion

/-! Each support is charged once. At size two, both orderings of
its edges are incident pairs, so the disjoint-pair deficit is exact. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {k n q s t : ℕ} {m : Fin k → ℕ} {D : Support m}

theorem fanSupports_pairs (D : Support m) :
    2 * (fanSupports D 2).card ≤ (incidentPairs D).card := by
  let R := fanSupports D 2
  have hp : (R : Set (Support m)).PairwiseDisjoint offDiag := by
    intro S hS T hT hn
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h₁ h₂
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp h₁
    obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
    have hc : ({x,y} : Support m).card = 2 := card_pair_eq_two_iff.mpr hxy
    have hs : ({x,y} : Support m) = S := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
      ((mem_fanSupports.mp hS).2.1.trans hc.symm).le
    have ht : ({x,y} : Support m) = T := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hx',singleton_subset_iff.mpr hy'⟩)
      ((mem_fanSupports.mp hT).2.1.trans hc.symm).le
    exact hn (hs.symm.trans ht)
  have he : R.biUnion offDiag ⊆ incidentPairs D := by
    intro z hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hz
    obtain ⟨hs,_,hfan⟩ := mem_fanSupports.mp hS
    obtain ⟨x,hx'⟩ := hfan.center
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hs hx,hs hy,hne⟩,no_disjoint_of_centered hx' hx hy⟩
  apply le_trans _ (card_le_card he)
  rw [card_biUnion hp]
  calc
    _ = ∑ _ ∈ R, 2 := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    _ ≤ _ := sum_le_sum fun S hS ↦ by
      rw [offDiag_card,(mem_fanSupports.mp hS).2.1]

private theorem charge_formula (r s t : ℕ) (u : ℕ) :
    (u:ℝ)*(1/((s:ℝ)*t.choose r)) =
      (r.factorial*u:ℕ)/((s:ℝ)*t.descFactorial r) := by
  rw [mul_one_div,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Nat.cast_mul,
    mul_left_comm (s:ℝ),mul_div_mul_left _ _ (by positivity : (r.factorial:ℝ) ≠ 0)]

private theorem fan_denom (hpair : LeastPair m s t) {a b : Fin k}
    (hab : a ≠ b) (r : ℕ) (hr : 0 < r) :
    s*t.descFactorial r ≤ m a*(m b).descFactorial r := by
  obtain ⟨ht,hs⟩ := hpair a b hab
  rcases le_total (m a) (m b) with h|h
  · rw [min_eq_left h] at ht
    rw [max_eq_right h] at hs
    exact (smallest_pair_star_denom ht hs h hr).2
  · rw [min_eq_right h] at ht
    rw [max_eq_left h] at hs
    exact (smallest_pair_star_denom ht hs h hr).1

private theorem fan_charge (hn : Fintype.card (Blocks m) = n)
    (ht : q+1 ≤ t) (hs : t ≤ s) (hpair : LeastPair m s t)
    {S : Support m} (h : S ∈ fanSupports D (q+1)) :
    supportMass n S ≤ 1/((s:ℝ)*t.choose (q+1)) := by
  obtain ⟨_,hc,a,b,p,T,hab,rfl⟩ := mem_fanSupports.mp h
  rw [card_fan] at hc
  have hp := card_pos.mp (show 0 < T.card by omega)
  rw [fan_mass hn hab p hp,hc]
  have h₀ : 0 < s := by omega
  have hd := fan_denom hpair hab.ne (q+1) (by omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm s,mul_left_comm (m a)] at hd
  have hh := Nat.le_of_mul_le_mul_left hd (Nat.factorial_pos _)
  apply one_div_le_one_div_of_le
  · exact mul_pos (Nat.cast_pos.mpr h₀) (Nat.cast_pos.mpr (Nat.choose_pos ht))
  · exact_mod_cast hh

theorem fanTerm_count_le (hn : Fintype.card (Blocks m) = n)
    (ht : q+1 ≤ t) (hs : t ≤ s) (hpair : LeastPair m s t) (D : Support m) :
    fanTerm n D q ≤ (((q+1).factorial*(fanSupports D (q+1)).card:ℕ):ℝ) /
      ((s:ℝ)*t.descFactorial (q+1)) := by
  calc
    _ ≤ ∑ _ ∈ fanSupports D (q+1), 1/((s:ℝ)*t.choose (q+1)) :=
      sum_le_sum fun _ h ↦ fan_charge hn ht hs hpair h
    _ = _ := by rw [sum_const,nsmul_eq_mul,charge_formula]

theorem fanTerm_le (hn : Fintype.card (Blocks m) = n) (ht : D.card ≤ t)
    (hs : t ≤ s) (hpair : LeastPair m s t) (q : ℕ) (hq : q < D.card) :
    fanTerm n D q ≤ starBudget D.card s t q := by
  classical
  have hc : (fanSupports D (q+1)).card ≤ D.card.choose (q+1) :=
    (card_filter_le _ _).trans_eq (card_powersetCard _ _)
  apply (fanTerm_count_le hn (Nat.succ_le_of_lt hq |>.trans ht) hs hpair D).trans
  rw [starBudget,Nat.descFactorial_eq_factorial_mul_choose D.card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hc)) (by positivity)

theorem fanTerm_gap (hn : Fintype.card (Blocks m) = n) (hd : 1 < D.card) (ht : D.card ≤ t)
    (hs : t ≤ s) (hpair : LeastPair m s t) :
    fanTerm n D 1 ≤ starBudget D.card s t 1 -
      ((orderedPairs D).card:ℝ)/((s:ℝ)*t*((t:ℝ)-1)) := by
  have ht' : 1 ≤ t := by omega
  have he : (s:ℝ)*t*((t:ℝ)-1) = (s:ℝ)*t.descFactorial (1+1) := by
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.descFactorial_zero,
      Nat.sub_zero,mul_one,Nat.cast_mul,Nat.cast_sub ht',Nat.cast_one]
    ring
  have hc : 2 * (fanSupports D 2).card + (orderedPairs D).card ≤ D.card.descFactorial 2 := by
    rw [add_comm,← ordered_incident_budget]
    exact Nat.add_le_add_left (fanSupports_pairs D) _
  rw [starBudget,he,← sub_div]
  apply (fanTerm_count_le (q := 1) hn (by omega) hs hpair D).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (show (1+1:ℕ).factorial * (fanSupports D (1+1)).card +
    (orderedPairs D).card ≤ D.card.descFactorial (1+1) from hc)

#print axioms fanSupports_pairs
#print axioms fanTerm_le
#print axioms fanTerm_gap
end
end KiwiLean.P6b.Exact
