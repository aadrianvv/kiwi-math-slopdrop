import KiwiLean.R406.SectorCover

/-! A comparison barrier upgrades bounds on the boundary rays to a
subexponential estimate throughout the complementary sector. Taking
integer powers avoids fractional powers of a holomorphic divisor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

variable {f g : ℂ → ℂ} {ρ a b : ℝ} {L : ℝ → ℝ}

structure Barrier (L : ℝ → ℝ) (a b : ℝ) (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  pos : ∀ t ∈ Icc a b, ∀ r : ℝ, 0 ≤ r → 1 ≤ ‖g (ray t r)‖
  left : ∃ c : ℝ, 0 < c ∧ Lower L (fun r => g (ray a r)) c
  right : ∃ c : ℝ, 0 < c ∧ Lower L (fun r => g (ray b r)) c
  bounded : ∀ t ∈ Icc a b, ∃ d : ℝ, Upper L (fun r => g (ray t r)) d

lemma OrderAtMost.nat_pow (o : OrderAtMost f ρ) (n : ℕ) (np : 0 < n) :
    OrderAtMost (fun z => f z ^ n) ρ := by
  intro c hc
  obtain ⟨M,mp,hM⟩ := o c hc
  refine ⟨n*M,by positivity,fun z => ?_⟩
  rw [norm_pow,mul_assoc,exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hM z) _

lemma quotient_decay {x : ℝ} {c : ℝ} (cp : 0 < c)
    (big : Tendsto L atTop atTop)
    (h : Upper L (fun r => f (ray x r)) 0)
    (j : Lower L (fun r => g (ray x r)) c) (n : ℕ) (np : 0 < n) :
    RayDecay (fun z => f z ^ n / g z) x := by
  have H : ∀ᶠ r in atTop, ‖f (ray x r) ^ n / g (ray x r)‖ ≤ exp (-(c/4)*L r) := by
    filter_upwards [h (c/4/n) (by positivity),j (c/2) (by linarith)] with r hr jr
    rw [norm_div,norm_pow]
    apply (div_le_div₀ (pow_nonneg (exp_pos _).le n) (pow_le_pow_left₀ (norm_nonneg _) hr n)
      (exp_pos _) jr).trans_eq
    rw [←exp_nat_mul,←exp_sub]
    congr 1
    field_simp
    ring
  exact squeeze_zero_norm' H (tendsto_exp_atBot.comp
    (big.const_mul_atTop_of_neg (show -(c/4) < 0 by linarith)))

lemma sector_improve (rp : 0 < ρ) (ab : a < b) (width : ρ * (b-a) < π)
    (o : OrderAtMost f ρ) (df : Differentiable ℂ f)
    (big : Tendsto L atTop atTop) (G : Barrier L a b g)
    (ha : Upper L (fun r => f (ray a r)) 0)
    (hb : Upper L (fun r => f (ray b r)) 0)
    {t : ℝ} (ht : t ∈ Icc a b) : Upper L (fun r => f (ray t r)) 0 := by
  intro ε ep
  obtain ⟨c,cp,hc⟩ := G.left
  obtain ⟨d,dp,hd⟩ := G.right
  obtain ⟨D,hD⟩ := G.bounded t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((D+2)/ε))
  have np : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_left _ _) hn)
  have dn := (div_lt_iff₀ ep).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨M,mp,B⟩ := sector_bound_div rp ab width (o.nat_pow n np) (df.pow n) G.entire G.pos
    (quotient_decay cp big ha hc n np) (quotient_decay dp big hb hd n np)
  filter_upwards [eventually_gt_atTop 0,hD (D+1) (by linarith),
    big.eventually (eventually_ge_atTop 0),
    (tendsto_exp_atTop.comp big).eventually (eventually_ge_atTop M)] with r hr dr lr mr
  have T := B t ht r hr
  rw [norm_div,norm_pow,div_le_iff₀ (zero_lt_one.trans_le (G.pos t ht r hr.le))] at T
  have U := T.trans (mul_le_mul (show M ≤ exp (L r) from mr) dr (norm_nonneg _) (exp_pos _).le)
  apply le_of_pow_le_pow_left₀ np.ne' (exp_pos _).le
  apply U.trans
  rw [←exp_add,←exp_nat_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right dn.le lr]

end KiwiLean.R406
