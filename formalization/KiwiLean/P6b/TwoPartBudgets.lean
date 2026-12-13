import KiwiLean.P6b.TwoPartLocalized

/-! A bounded selection of edges already gets the full multiplier to
arbitrary additive tolerance, independently of the true edge burden. -/
namespace KiwiLean.P6b.TwoPart
open Finset
open scoped Classical
noncomputable section

theorem select_level {τ : ℝ} (hτ : 0 < τ) :
    ∃ H : ℕ, ∀ h : ℕ, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      U b (min h H) ≤ U b h + τ := by
  obtain ⟨H,hH⟩ := exists_nat_gt (1/τ)
  refine ⟨H,?_⟩
  intro h b hb hb'
  rcases le_total h H with hl|hl
  · rw [min_eq_left hl]
    exact le_add_of_nonneg_right hτ.le
  · rw [min_eq_right hl]
    have h₀ : b/((H:ℝ)+1) ≤ τ := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hb',hτ,(div_lt_iff₀ hτ).mp hH]
    unfold U
    linarith only [h₀,show 0 ≤ b/((h:ℝ)+1) by positivity]

theorem finite_budgets {T : Type} [Fintype T] [Nonempty T] (δ : T → ℝ)
    (N : T → ℕ) (hδ : ∀ i, 0 < δ i) {b : ℝ} (hb : 0 < b) (H : ℕ) (S : ℝ) :
    ∃ x : ℝ, 0 < x ∧ 4*x ≤ b/2 ∧ ∃ M : ℕ, ∀ i : T, ∀ n w k : ℕ,
      M ≤ n → k ≤ H → w + k = n →
      0 < w ∧ n ≤ 2*w ∧ N i ≤ w ∧ 4*x ≤ δ i ∧ (k:ℝ)*(1+|S|) ≤ x*n := by
  obtain ⟨p,_,hp⟩ := exists_min_image univ δ univ_nonempty
  obtain ⟨q,_,hq⟩ := exists_max_image univ N univ_nonempty
  let x := min (b/8) (δ p/4)
  have hx : 0 < x := lt_min (by positivity) (div_pos (hδ p) (by norm_num))
  obtain ⟨L,hL⟩ := exists_nat_gt ((H:ℝ)*(1+|S|)/x)
  have h₁ : 4*x ≤ b/2 := by
    unfold x
    linarith only [min_le_left (b/8) (δ p/4)]
  refine ⟨x,hx,h₁,L+2*H+N q+1,?_⟩
  intro i n w k hn hk he
  have hn' := hq i (mem_univ i)
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · unfold x
    linarith only [min_le_right (b/8) (δ p/4),hp i (mem_univ i)]
  · have h₀ : (H:ℝ)*(1+|S|)/x ≤ n := hL.le.trans (Nat.cast_le.mpr (by omega))
    rw [mul_comm x]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)).trans
      ((div_le_iff₀ hx).mp h₀)

#print axioms select_level
#print axioms finite_budgets
end
end KiwiLean.P6b.TwoPart
