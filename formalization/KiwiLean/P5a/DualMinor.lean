import KiwiLean.P5a.DualReward

/-! A one-step killed-walk comparison avoiding any bound on the
third moment of the step law. On interior test functions the cost
of clipping one endpoint is bounded by the opposite second moment. -/
namespace KiwiLean.P5a.Crossing.Dual
noncomputable section

theorem clip_price {a b d D : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hd : D ≤ d) :
    b - a / D^2 * b^2 ≤ (a+b) * min b d / (a + min b d) := by
  rcases le_or_gt b d with h | h
  · rw [min_eq_left h,mul_div_cancel_left₀ _ (add_pos ha hb).ne']
    exact sub_le_self _ (by positivity)
  have hd' := hD.trans_le hd
  have he : a*b ≤ a / D^2 * b^2 * d := by
    have hh : D^2 ≤ b*d := by
      rw [sq]
      exact mul_le_mul (hd.trans h.le) hd hD.le hb.le
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hh (mul_pos ha hb).le]
  rw [min_eq_right h.le,le_div_iff₀ (add_pos ha hd')]
  have h₀ : 0 ≤ a / D^2 * b^2 * a := by positivity
  linarith only [he,h₀,mul_pos ha hd']

theorem clip_pay {a b l u D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hD : 0 < D) (_hl : D ≤ l) (hu : D ≤ u)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hleft : ∀ x, x ≤ -l → f x = 0) :
    (b - a / D^2 * b^2) * f (-a) ≤
      (a+b) * min b u / (min a l + min b u) * f (-min a l) := by
  rcases le_or_gt a l with h | h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_right (clip_price ha hb hD hu) (hf _)
  · rw [min_eq_right h.le,hleft _ (neg_le_neg h.le),hleft _ le_rfl,mul_zero,mul_zero]

def clipped (p b : Proposal) : Proposal := (min p.1 b.1,min p.2 b.2)

theorem clip_minor {p b : Proposal} {D : ℝ} (hp : live p) (hD : 0 < D)
    (hl : D ≤ b.1) (hu : D ≤ b.2)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hleft : ∀ x, x ≤ -b.1 → f x = 0) (hright : ∀ x, b.2 ≤ x → f x = 0) :
    (p.2 - p.1 / D^2 * p.2^2) * f (-p.1) + (p.1 - p.2 / D^2 * p.1^2) * f p.2 ≤
      (p.1+p.2) * quote f (clipped p b) (clipped p b) := by
  have h₁ := clip_pay hp.1 hp.2 hD hl hu hf hleft
  have h₂ := clip_pay hp.2 hp.1 hD hu hl (f := fun x ↦ f (-x)) (fun x ↦ hf (-x))
    (fun x hx ↦ hright _ (by linarith))
  simp only [neg_neg,add_comm p.2 p.1,add_comm (min p.2 b.2) (min p.1 b.1)] at h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  simp only [quote,clipped]
  ring

theorem clip_cap {a b l u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hleft : ∀ x, x ≤ -l → f x = 0) :
    (a+b) * min b u / (min a l + min b u) * f (-min a l) ≤ b * f (-a) := by
  rcases le_or_gt a l with h | h
  · rw [min_eq_left h]
    refine mul_le_mul_of_nonneg_right ?_ (hf _)
    rw [div_le_iff₀ (add_pos ha (lt_min hb hu))]
    linarith only [mul_le_mul_of_nonneg_left (min_le_left b u) ha.le]
  · rw [min_eq_right h.le,hleft _ (neg_le_neg h.le),hleft _ le_rfl,mul_zero,mul_zero]

theorem clip_upper {p b : Proposal} (hp : live p) (hb : live b)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hleft : ∀ x, x ≤ -b.1 → f x = 0) (hright : ∀ x, b.2 ≤ x → f x = 0) :
    quote f (clipped p b) (clipped p b) ≤ quote f p p := by
  have h₁ := clip_cap hp.1 hp.2 hb.2 hf hleft
  have h₂ := clip_cap hp.2 hp.1 hb.1 (l := b.2) (f := fun x ↦ f (-x)) (fun x ↦ hf (-x))
    (fun x hx ↦ hright _ (by linarith))
  simp only [neg_neg,add_comm p.2 p.1,add_comm (min p.2 b.2) (min p.1 b.1)] at h₂
  change quote f (clipped p b) (clipped p b) ≤
    (p.2 * f (-p.1) + p.1 * f p.2) / (p.1+p.2)
  rw [le_div_iff₀ (add_pos hp.1 hp.2)]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  simp only [quote,clipped]
  ring

#print axioms clip_minor
#print axioms clip_upper
end
end KiwiLean.P5a.Crossing.Dual
