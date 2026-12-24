import KiwiLean.P5e.ConeSurvival

/-! No asymptotic expansion is needed for cone survival.
U and V are the mass and the second moment of the weighted survivor
measure. The arbitrarily small coefficients come from inner regularity
of bounded subsets of the exterior and subquadratic growth of the price. -/
namespace KiwiLean.P5e.Cone
open Real
noncomputable section

theorem bootstrap {U V : ℝ → ℝ} {D b : ℝ} (hd : 0 < D) (hb : 0 < b) (hb' : b < 2)
    (base : ∀ t, 1 ≤ t → t ≤ 2 → U t ≤ b ∧ V t ≤ D*b)
    (step : ∀ t, 1 ≤ t → 2*V (2*t) ≤ b*(V t + D*U t))
    (strip : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, ∀ t, 1 ≤ t →
      U (2*t) ≤ A + δ*V (2*t) + δ*U t)
    (price : ∀ δ : ℝ, 0 < δ → ∃ A > (0:ℝ), ∀ t, 1 ≤ t →
      1 ≤ A*U t + δ*V t) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ t, 1 ≤ t → c ≤ U t ∧ U t ≤ C := by
  let L := D + b*D/(2-b)
  have he : 0 < 2-b := sub_pos.mpr hb'
  have hl : D ≤ L := le_add_of_nonneg_right (by positivity)
  have hl' : 0 < L := hd.trans_le hl
  have hc : b*(L+D) ≤ 2*L := by
    have hu : b*D/(2-b) ≤ L := le_add_of_nonneg_left hd.le
    linarith only [(div_le_iff₀ he).mp hu]
  let δ := (1/2:ℝ)/(L+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨A,hA⟩ := strip δ hδ
  let C := max b (2*A)
  have hm : b ≤ C := le_max_left _ _
  have hAC : 2*A ≤ C := le_max_right _ _
  have hC : 0 < C := hb.trans_le hm
  have h : ∀ n : ℕ, ∀ t : ℝ, 1 ≤ t → t ≤ n → U t ≤ C ∧ V t ≤ L*C := by
    intro n
    induction n with
    | zero => intro t ht hn; norm_num at hn; linarith
    | succ n ih =>
      intro t ht hn
      by_cases hg : t ≤ 2
      · obtain ⟨hu,hv⟩ := base t ht hg
        exact ⟨hu.trans hm,hv.trans (mul_le_mul hl hm hb.le hl'.le)⟩
      have ht' : 1 ≤ t/2 := by linarith
      obtain ⟨hu,hv⟩ := ih (t/2) ht' (by rw [Nat.cast_succ] at hn; linarith)
      have hr := step (t/2) ht'
      have hs := hA (t/2) ht'
      rw [show 2*(t/2) = t by ring] at hr hs
      have hv' : V t ≤ L*C := by
        have h₁ := mul_le_mul_of_nonneg_left
          (add_le_add hv (mul_le_mul_of_nonneg_left hu hd.le)) hb.le
        linarith only [hr,h₁,mul_le_mul_of_nonneg_right hc hC.le]
      refine ⟨?_,hv'⟩
      have hx : δ*(L+1) = 1/2 := div_mul_cancel₀ _ (by positivity)
      linarith only [hs,hAC,mul_le_mul_of_nonneg_left hv' hδ.le,
        mul_le_mul_of_nonneg_left hu hδ.le,congrArg (fun y : ℝ ↦ y*C) hx]
  obtain ⟨M,hM,hx⟩ := price (1/2/(L*C)) (by positivity)
  refine ⟨1/2/M,by positivity,C,hC,fun t ht ↦ ?_⟩
  obtain ⟨n,hn'⟩ := exists_nat_gt t
  obtain ⟨hu,hv⟩ := h n t ht hn'.le
  refine ⟨(div_le_iff₀ hM).mpr ?_,hu⟩
  have h₁ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/2/(L*C))
  rw [div_mul_cancel₀ _ (by positivity)] at h₁
  linarith only [hx t ht,h₁]

#print axioms bootstrap
end
end KiwiLean.P5e.Cone
