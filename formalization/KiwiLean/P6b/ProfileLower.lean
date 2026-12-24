import KiwiLean.P6b.ProfileSelection
import KiwiLean.P6b.SplitBounds

/-! Simultaneous construction side of the three-or-more-class
lattice formula. The two constructions are selected along the same
subsequence, even at exact integer targets. -/
namespace KiwiLean.P6b.Spread
open KiwiLean.P6a KiwiLean.P6b.Extremes Filter
open scoped Topology
noncomputable section

private theorem relative_transfer {A B M : ℕ → ℝ} {r ε : ℝ} (hr : 0 < r)
    (hM : Tendsto M atTop (𝓝 r))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, r-δ ≤ A i ∧ B i ≤ r⁻¹+δ)
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, (1-ε)*M i ≤ A i ∧ B i*M i ≤ 1+ε := by
  have hp : (1-ε)*r < r := by linarith only [mul_pos hε hr]
  have hm : r⁻¹ < (1+ε)/r := by
    rw [← one_div]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ hε) hr
  obtain ⟨x,hx,hx'⟩ := exists_between hp
  obtain ⟨y,hy,hy'⟩ := exists_between hm
  filter_upwards [h (r-x) (sub_pos.mpr hx'), h (y-r⁻¹) (sub_pos.mpr hy),
    (hM.const_mul (1-ε)).eventually_lt_const hx,
    (hM.const_mul y).eventually_lt_const ((lt_div_iff₀ hr).mp hy'),
    hM.eventually_const_lt hr] with i h₁ h₂ h₃ h₄ h₅
  refine ⟨h₃.le.trans (by linarith only [h₁.1]), le_trans ?_ h₄.le⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [h₂.2]) h₅.le

variable {t : ℕ} {p ε : ℝ} {H : ℝ → ℝ}

/-- Unlike the upper side, this requires no structural reduction of
the arbitrary competing graph, only the integer maximizing rule. -/
theorem profile_lower (h : Scalar.Profile H) (ht : 2 ≤ t)
    (hl : 1/((t:ℝ)+1) < p) (hu : p < 1/(t:ℝ)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (1-ε)*profileMax t p n ≤ plusRatio t H p n ∧
      minusRatio t H p n * profileMax t p n ≤ 1+ε := by
  let P (n : ℕ) := (1-ε)*profileMax t p n ≤ plusRatio t H p n ∧
      minusRatio t H p n * profileMax t p n ≤ 1+ε
  by_contra hb
  have hf : ∃ᶠ n in atTop, ¬ P n := by
    intro he
    exact hb (he.mono fun _ h' ↦ not_not.mp h')
  obtain ⟨N,hN,hbad⟩ := exists_seq_forall_of_frequently hf
  have ht' : 1 ≤ t := by omega
  obtain ⟨φ,d,K,hφ,hd,hK,hs,hk,hm⟩ := profile_selection ht' hl hu hN
  let n := N ∘ φ
  let j (i : ℕ) := chosen t p (n i)
  have hn : Tendsto n atTop atTop := hN.comp hφ.tendsto_atTop
  let r := Real.exp (-(gamma t p)*d)/((K:ℝ)+1)
  have hr : 0 < r := by unfold r; positivity
  have he : ∀ᶠ i in atTop, P (n i) := by
    refine relative_transfer (A := fun i ↦ plusRatio t H p (n i))
      (B := fun i ↦ minusRatio t H p (n i)) hr hm ?_ hε
    intro δ hδ
    rcases hd.eq_or_lt with he|he
    · have h₀ : Tendsto (fun i ↦ (j i:ℝ)-target t p (n i)) atTop (𝓝 0) := by
        rw [he]
        exact hs
      have hh := zero_bounds h ht' hl hu hn (j := j) h₀ (K := K) hk hδ
      have hr' : r = 1/((K:ℝ)+1) := by
        unfold r
        rw [← he, mul_zero, Real.exp_zero]
      rw [hr']
      exact hh
    · have hh := positive_bounds h ht hl hu hn (j := j) (d := d) hs he hδ
      have hr' : r = Real.exp (-(gamma t p)*d) := by
        unfold r
        rw [hK he, Nat.cast_zero, zero_add, div_one]
      rw [hr']
      exact hh
  obtain ⟨i,hi⟩ := he.exists
  exact hbad (φ i) hi

#print axioms profile_lower
end
end KiwiLean.P6b.Spread
