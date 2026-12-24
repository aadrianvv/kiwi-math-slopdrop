import KiwiLean.R411.BarrierIteration

/-! # Pointwise control for all initial interpolation products

Roots may coincide, and the number of roots may be strictly below
the degree cap. Scaling the width preserves the same barrier step.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Polynomial Finset

def term (m : ℕ) (z : ℕ → ℝ) : ℝ[X] := ∏ i ∈ range m, (X-C (z i))

def Capped (n : ℕ) (b : ℝ) (m : ℕ) (z : ℕ → ℝ) :=
  m ≤ n ∧ ∀ i < m, min b (grid ((i:ℝ)/n)) ≤ z i

variable {n k m : ℕ} {a b d u : ℝ} {z : ℕ → ℝ}

theorem term_monic (m : ℕ) (z : ℕ → ℝ) : (term m z).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (z i)

theorem term_splits (m : ℕ) (z : ℕ → ℝ) : (term m z).Splits :=
  Splits.prod fun i _ => Splits.X_sub_C (z i)

theorem term_roots (m : ℕ) (z : ℕ → ℝ) :
    (term m z).roots = (range m).val.map z := by
  rw [term,Polynomial.roots_prod _ _ (term_monic m z).ne_zero]
  simp only [roots_X_sub_C,Multiset.bind_singleton]

theorem term_phi (m : ℕ) (z : ℕ → ℝ) (x : ℝ) :
    phi (term m z) x = ∑ i ∈ range m, 1/(z i-x) := by
  rw [phi,←roots_sum _ (fun y => 1/(y-x)),term_roots,Multiset.map_map]
  rfl

theorem grid_nonneg (t : ℝ) : 0 ≤ grid t := sub_nonneg.mpr (Real.cos_le_one _)

theorem Capped.nonneg (hc : Capped n b m z) (hb : 0 ≤ b) (i : indices (term m z)) :
    0 ≤ root (term m z) i := by
  have hh : root (term m z) i ∈ (term m z).roots := Multiset.mem_toList.mp (List.get_mem _ i)
  rw [term_roots] at hh
  obtain ⟨j,hj,h⟩ := Multiset.mem_map.mp hh
  rw [←h]
  exact (le_min hb (grid_nonneg _)).trans (hc.2 _ (mem_range.mp hj))

theorem Capped.phi_le (hc : Capped n (a*b) m z) (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : 0 < b)
    (hu : 0 < u) : a * phi (term m z) (-(a*u)) ≤ barrier n u b := by
  rw [term_phi,mul_sum,barrier]
  have hp (i : ℕ) : 0 < u+min b (grid ((i:ℝ)/n)) :=
    add_pos_of_pos_of_nonneg hu (le_min hb.le (grid_nonneg _))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hc.1)
    (fun i _ _ => (one_div_pos.mpr (hp i)).le))
  apply sum_le_sum
  intro i hi
  have hl := hc.2 i (mem_range.mp hi)
  have he : a * min b (grid ((i:ℝ)/n)) ≤ z i := by
    rw [mul_min_of_nonneg _ _ ha.1.le]
    exact (min_le_min le_rfl (mul_le_of_le_one_left (grid_nonneg _) ha.2)).trans hl
  have hz : 0 < z i - -(a*u) := by
    have := mul_pos ha.1 (hp i)
    linarith
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ hz (hp i)]
  linarith

theorem term_bound (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hd : d ∈ Set.Ioc 0 (distance n k))
    (hc : Capped n (adjustedWidth n k d) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| := by
  have hn : 0 < n := by omega
  have hk' : 0 < k := by omega
  have hw : 0 < width n k := by unfold width; positivity
  have hu : 0 < start n k := by unfold start; positivity
  have ht := hd.1.trans_le hd.2
  let a := d / distance n k
  have ha : a ∈ Set.Ioc (0:ℝ) 1 := ⟨div_pos hd.1 ht,(div_le_one ht).mpr hd.2⟩
  have hb : 0 ≤ adjustedWidth n k d := (mul_pos ha.1 hw).le
  have he := hc.phi_le ha hw hu
  have hp := mul_pos ha.1 hu
  apply derivative_comparison (x := -(a*start n k)) (term_splits _ _)
    (fun i => (neg_neg_of_pos hp).trans_le (hc.nonneg hb i))
    hd.1.le (by linarith [hd.1]) hk'
  have hh : d/2 - -(a*start n k) = (start n k + distance n k/2)*a := by
    dsimp [a]
    field_simp
    ring
  rw [hh,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt (barrier_lt hk hr range)

#print axioms term_bound
end KiwiLean.R411.Collar
