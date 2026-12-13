import KiwiLean.P4a.SchurScale

/-! Scale up all fast-slow correlations by the same factor c>1. -/
namespace KiwiLean.P4a
open Real Matrix Finset
noncomputable section

theorem triangular_smul {ι : Type} [DecidableEq ι] (f d : ι → ℝ) (a c : ℝ) :
    c • triangular f d a =
      triangular (fun i ↦ c*f i) (fun i ↦ c*d i) (c*a) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · by_cases h : i = j <;> simp [triangular,h]
  · simp [triangular]
  · simp [triangular]
  · simp [triangular]

variable {H a w t : ℝ}

theorem projected_det_le_one (h₁ : H < 1) (ht : 0 < t) (a w : ℝ) (s : Finset ℕ) :
    (joint (projected H a w t s)).det ≤ 1 := by
  rw [projected_det h₁ ht]
  have hi (i : ℕ) (_ : i ∈ s) : 0 ≤ 1 - (fastDiag H t i)^2 :=
    (decay_gap (zero_lt_one.trans (rate_gt_one h₁ i)) ht).le
  have hh := Finset.sum_nonneg (s := s) (fun i _ ↦ schurCost_nonneg h₁ ht a w i)
  apply le_trans (mul_le_of_le_one_right (prod_nonneg hi) (by linarith [sq_nonneg (exp (-a*t))]))
  exact prod_le_one₀ hi (fun _ _ ↦ sub_le_self _ (sq_nonneg _))

theorem projected_expansion (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (ht : 0 < t) :
    ∃ c δ : ℝ, 1 < c ∧ 0 < δ ∧ ∀ s : Finset ℕ,
      (joint (c • projected H a w t s)).PosDef ∧ δ ≤ (joint (c • projected H a w t s)).det := by
  let m := exp (-a*t)^2 + ∑' i, schurCost H a w t i
  let q := exp (-t)^2
  obtain ⟨hs,hb⟩ := schur_budget h₀ h₁ ha ha' hw ht
  have hm : 0 ≤ m := add_nonneg (sq_nonneg _) (tsum_nonneg (schurCost_nonneg h₁ ht a w))
  have hm' : m < 1 := by unfold m; linarith
  have hq : q < 1 := by
    have hh := exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    unfold q
    nlinarith [exp_pos (-t)]
  have he (n : ℕ) : (fastDiag H t n)^2 ≤ q := by
    have hh := rate_gt_one h₁ n
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by nlinarith)) _
  obtain ⟨c,ρ,hc⟩ := dilation_exists (sq_nonneg _) hq hm hm'
  obtain ⟨p,hp,hf⟩ := hc.product _ (fast_square h₁ ht) he
  refine ⟨c,_,hc.scale,mul_pos hp hc.slack,fun s ↦ ?_⟩
  let f (i : ↥s) := fastDiag H t i
  let d (i : ↥s) := normalizedRow H a w t i
  have hg (i : ↥s) : 0 < 1 - (c*f i)^2 := by rw [mul_pow]; exact hc.strict (he i)
  have hl : exp (-a*t)^2 + ∑ i, (d i)^2 / (1 - (f i)^2) ≤ m := by
    have hx := (Finset.sum_attach s (schurCost H a w t)).trans_le
      (hs.sum_le_tsum s (fun i _ ↦ schurCost_nonneg h₁ ht a w i))
    exact add_le_add (le_refl _) hx
  have hx := hc.pivot_bound f d _ (fun i ↦ he i) hl
  rw [projected,triangular_smul]
  refine ⟨joint_posDef (innovation_posDef _ _ _ hg (hc.slack.trans_le hx)),?_⟩
  rw [joint,det_fromBlocks_one₁₁,innovation_det _ _ _ hg]
  have hu := (hf s).trans_eq (Finset.prod_attach s
    (fun i ↦ 1 - (c*fastDiag H t i)^2)).symm
  exact mul_le_mul hu hx hc.slack.le (hp.trans_le hu).le

#print axioms projected_expansion
end
end KiwiLean.P4a
