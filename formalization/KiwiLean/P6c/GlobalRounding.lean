import KiwiLean.P6c.GlobalInteger

/-! A one-sided rounding estimate from convexity, without differentiating products. -/
namespace KiwiLean.P6c.Global
open Finset
noncomputable section

variable {r N m : ℕ}

private theorem score_nonneg (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {n : ℝ} (hn : 0 < n) {x : Fin r → ℝ} (hx : x ∈ box r) : 0 ≤ score p n x := by
  unfold score
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun t _ ↦
    inv_nonneg.mpr (den_pos (p σ) hn hx t).le

private theorem score_bound (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {n : ℝ} (hn : 0 < n) {z : Fin r → ℝ} (hz : ∀ i, z i ≤ 3/4) :
    score p n z ≤ 4 ^ r := by
  have hf : (0 : ℝ) < r.factorial := by positivity
  unfold score
  rw [div_le_iff₀ hf]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ _t : Fin r, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      have hden (t : Fin r) : 1/4 ≤ den (p σ) n z t := by
        have h : 0 < ((t.val : ℝ) + 1) / n := by positivity
        unfold den
        linarith [hz (p σ t)]
      have hp (t : Fin r) : 0 < den (p σ) n z t := by linarith [hden t]
      apply Finset.prod_le_prod₀ (fun t _ ↦ inv_nonneg.mpr (hp t).le)
      intro t _
      change (den (p σ) n z t)⁻¹ ≤ 4
      rw [← one_div, div_le_iff₀ (hp t)]
      linarith [hden t]
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, sum_const, card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Pull a secant through x and y until its other endpoint lies a fixed
distance from the coordinate singularities. The other endpoint need not
belong to the sorted simplex: the same fixed selector is used throughout. -/
theorem one_sided_error (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {n : ℝ} (hn : 0 < n) {x y : Fin r → ℝ} (hx : ∀ i, x i ≤ 1/2)
    (hy : y ∈ box r) (hd : ∀ i, n * (x i - y i) ≤ 1) :
    score p n x ≤ score p n y + 4 ^ (r + 1) / n := by
  let z (i : Fin r) := x i + n * (x i - y i) / 4
  let a := n / (n + 4)
  let b := 4 / (n + 4)
  have hz (i : Fin r) : z i ≤ 3/4 := by unfold z; linarith [hd i, hx i]
  have hz' : z ∈ box r := fun i ↦ (hz i).trans (by norm_num)
  have h4 : 0 < n + 4 := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have ha' : a ≤ 1 := (div_le_iff₀ h4).mpr (by linarith)
  have hb' : b ≤ 4/n := by
    unfold b
    rw [div_le_div_iff₀ h4 hn]
    linarith
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, div_self h4.ne']
  have he : a • y + b • z = x := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b, z]
    field_simp
    ring
  have h := (score_convex p hn).2 hy hz' ha hb hab
  rw [he, smul_eq_mul, smul_eq_mul] at h
  have h₁ := mul_le_of_le_one_left (score_nonneg p hn hy) ha'
  have h₂ := mul_le_mul hb' (score_bound p hn hz) (score_nonneg p hn hz') (by positivity)
  have h₃ : 4/n * (4 : ℝ)^r = 4 ^ (r + 1) / n := by rw [pow_succ]; ring
  rw [h₃] at h₂
  exact h.trans (add_le_add h₁ h₂)

theorem rounded_error (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    (hr : 2 ≤ r) (hN : 0 < N) (hD : 0 < shortage r N m) (hD' : shortage r N m < 1)
    (k : Fin r) (hk : k.val = 0) :
    score p N (vertex (shortage r N m) k) ≤
      score p N (deficit N (rounded r m)) + 4 ^ (r + 1) / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (0 : ℝ) < r := by linarith
  have hm : m < r * N := by
    have H := (div_lt_iff₀ hn).mp (sub_pos.mp hD)
    exact_mod_cast H
  have he (i : Fin r) : vertex (shortage r N m) k i = shortage r N m / r := by
    simp [vertex, good, Fin.le_def, tailSize, hk]
  have hround := (rounded_witness (by omega : 0 < r) hm).2.2.2
  apply one_sided_error p hn
  · intro i
    rw [he, div_le_iff₀ hr']
    linarith
  · intro i
    unfold deficit
    exact sub_le_self _ (by positivity)
  · intro i
    have H : (N : ℝ) * (vertex (shortage r N m) k i - deficit N (rounded r m) i) =
        (rounded r m i : ℝ) - (m : ℝ) / r := by
      rw [he, deficit, shortage]
      field_simp
      ring
    rw [H]
    exact (abs_le.mp (hround i)).2

/-- Uniform localization for the balanced endpoint with no rounding premise. -/
theorem balanced_locality (p : Equiv.Perm (Fin r) → Fin r → Fin r)
    {g : ℝ} (hr : 2 ≤ r) (hN : 0 < N) (hD : 0 < shortage r N m)
    (hD' : shortage r N m < 1) (hg : 0 < g) {d : Fin r → ℕ} (hd : Antitone d)
    (hb : ∀ i, d i ≤ N) (hs : ∑ i, d i = m) (opt : Optimal p N m d)
    (k : Fin r) (hk : tailSize k = r)
    (gap : ∀ j, j ≠ k → score p N (vertex (shortage r N m) j) + g ≤
      score p N (vertex (shortage r N m) k)) :
    ∀ i, |(d i : ℝ) - (m : ℝ) / r| ≤ 4 ^ (r + 1) / g := by
  have hzero : k.val = 0 := by unfold tailSize at hk; omega
  exact balanced_box p hN hD hD' hg hd hb hs opt k hzero gap
    (rounded_error p hr hN hD hD' k hzero)

#print axioms rounded_error
#print axioms balanced_locality
end
end KiwiLean.P6c.Global
