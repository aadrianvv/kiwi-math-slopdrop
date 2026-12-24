import KiwiLean.P4b.SpeedChoice

/-! The two speed-ups in Section 4. All Gaussian input is isolated in
`Principle`, the uniform comparison of stationary rates. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def PositiveRates (θ : ℝ → ℝ) : Prop := ∀ h ∈ Ioo (0:ℝ) 1, 0 < θ h

variable {θ : ℝ → ℝ} {a b d l κ c C M t L η δ : ℝ}

theorem paired (hθ : Principle θ) (hp : PositiveRates θ) (ha : 0 < a) (ha' : a < 1/2) :
    θ (1-a) < θ a := by
  obtain ⟨M,hM,hs⟩ := uniform_shapes ha
  obtain ⟨d,hd,hd',hdm⟩ := budget_exists hM (show 0 < lead a / 5 from
    div_pos (lead_pos ha ha') (by norm_num))
  obtain ⟨L,hL,hcut⟩ := calibrated hθ ha hd hd'
  have hb : 1-a ∈ band a := ⟨by linarith,le_rfl⟩
  have hv := hp (1-a) ⟨by linarith,by linarith⟩
  have hδ := dilation_pos hd zero_lt_one hL
  refine lt_of_lt_of_le (lt_mul_of_one_lt_left hv (show 1 < 1+dilation d 1 L/2 by linarith))
    (hcut 1 zero_lt_one le_rfl a ⟨le_rfl,by linarith⟩ _ hb hv.le
      (abs_le.mpr ⟨by linarith,by linarith⟩) ?_)
  intro r hr
  have hx := compact_dilate ha hM hs hb ha hb.1 (by linarith) hL hd hd'
    zero_lt_one le_rfl hr
  have hy : lead a/5 * lagWeight a r ≤ R (1-a) r - R a r := by
    rw [lagWeight, ← mul_assoc]
    exact complementary ha ha' hr.1
  linarith only [hx, hy, mul_le_mul_of_nonneg_right hdm (weight_nonneg a r)]

private theorem near_weight (hL : 1 ≤ L) (he : 0 < η) (he' : η ≤ 1/(1+L))
    (ht : t ∈ Icc (0:ℝ) L) :
    lagWeight (1/2-η) t ≤ exp 1 * lagWeight (1/2) t := by
  rw [weight_shift (1/2-η) (1/2)]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (weight_nonneg _ _)
  rw [le_div_iff₀ (by linarith)] at he'
  linarith only [mul_le_mul_of_nonneg_left ht.2 he.le, he, he']

theorem near_relative (hθ : Principle θ) (hp : PositiveRates θ) :
    ∃ r k : ℝ, 0 < r ∧ r ≤ 1/4 ∧ 0 < k ∧ ∀ a b : ℝ,
      1/2-r < a → a < b → b < 1/2+r → (1+k*(b-a))*θ b ≤ θ a := by
  have hl : (0:ℝ) < 1/4 := by norm_num
  obtain ⟨M,hM,hs⟩ := uniform_shapes hl
  obtain ⟨d,hd,hd',hdm⟩ := budget_exists hM (show 0 < (1/80:ℝ)/exp 1 by positivity)
  rw [le_div_iff₀ (exp_pos _)] at hdm
  obtain ⟨L,hL,hcut⟩ := calibrated hθ hl hd hd'
  obtain ⟨ρ,hρ,hρ',hg⟩ := midpoint_gap L
  let r := min ρ (1/(1+L))
  have h₀ : 0 < 1+L := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ ρ := min_le_left _ _
  have hr₂ : r ≤ 1/4 := hr₁.trans hρ'
  refine ⟨r,d/(1+L)/2,hr,hr₂,by positivity,?_⟩
  intro a b ha hab hb
  have h₁ : a ∈ band (1/4) := ⟨by linarith,by linarith⟩
  have h₂ : b ∈ band (1/4) := ⟨by linarith,by linarith⟩
  have hη := sub_pos.mpr hab
  have hη' : b-a ≤ 1 := by linarith
  have hv := hp b ⟨by linarith,by linarith⟩
  rw [show d/(1+L)/2*(b-a) = dilation d (b-a) L/2 by unfold dilation; ring]
  refine hcut _ hη hη' a h₁ b h₂ hv.le (by rw [abs_sub_comm, abs_of_pos hη]) ?_
  intro t ht
  have hx := compact_dilate hl hM hs h₂ (show 0 < 1/2-r by linarith)
    (by linarith) (by linarith) hL hd hd' hη hη' ht
  have hy := hg a b (by linarith) hab (by linarith) t ht
  have hw := near_weight hL hr (min_le_right _ _) ht
  have hq : 2*M*d*lagWeight (1/2-r) t ≤ 1/80 * lagWeight (1/2) t := by
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*M*d by positivity),
      mul_le_mul_of_nonneg_right hdm (weight_nonneg (1/2) t)]
  linarith only [hx,hy,mul_le_mul_of_nonneg_right hq hη.le]

theorem near_linear (hθ : Principle θ) (hp : PositiveRates θ) :
    ∃ r k : ℝ, 0 < r ∧ r ≤ 1/4 ∧ 0 < k ∧ ∀ a b : ℝ,
      1/2-r < a → a < b → b < 1/2+r → k*(b-a) ≤ θ a - θ b := by
  obtain ⟨r,k,hr,hr',hk,hg⟩ := near_relative hθ hp
  let z := 1/2+r/2
  have hz : 0 < θ z := hp z ⟨by unfold z; linarith,by unfold z; linarith⟩
  refine ⟨r/2,k*θ z,by positivity,by linarith,by positivity,?_⟩
  intro a b ha hab hb
  have hv : θ z ≤ θ b := by
    refine le_trans (le_mul_of_one_le_left hz.le ?_) (hg b z (by linarith) hb (by unfold z; linarith))
    exact le_add_of_nonneg_right (mul_nonneg hk.le (sub_nonneg.mpr (le_of_lt hb)))
  have ht := hg a b (by linarith) hab (by linarith)
  linarith only [ht, mul_le_mul_of_nonneg_left hv (mul_pos hk (sub_pos.mpr hab)).le]

#print axioms paired
#print axioms near_linear
end
end KiwiLean.P4b
