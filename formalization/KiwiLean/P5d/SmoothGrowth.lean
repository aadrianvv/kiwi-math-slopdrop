import KiwiLean.P5d.SmoothRecurse

/-! The harmonic factors for all levels cost o(1) even after
the logarithmic deletion multiplicity. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Filter Real KiwiLean.P5d.Haar
open scoped Topology
noncomputable section

private theorem overhead_bound (k : ℕ) (hk : 1 ≤ (k:ℝ)) :
    overhead k ≤ 7*loss k ∧ 1+overhead k ≤ 8 := by
  have ht := loss_nonneg k
  have hu : loss k ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hk)
  have he : overhead k ≤ 7*loss k := by
    have hh := pow_le_pow_of_le_one ht hu (by decide : 1 ≤ 3)
    have hh' := pow_le_pow_of_le_one ht hu (by decide : 1 ≤ 2)
    unfold overhead
    linarith only [hh,hh']
  exact ⟨he,by linarith only [hu,he]⟩

private theorem factor_bound (k : ℕ) (hk : 1 ≤ (k:ℝ)) :
    levelFactor k ^ (k+1) ≤ exp (56/k) := by
  unfold levelFactor
  rw [← Real.exp_nat_mul,Nat.cast_succ]
  apply exp_le_exp.mpr
  have ho := overhead_nonneg k
  have hh : (k:ℝ)+1 ≤ 2*k := by linarith
  have hh' : 1+(k:ℝ) ≤ 2*k := by linarith
  have hp := zero_lt_one.trans_le hk
  calc
    _ ≤ (2*k) * ((7*loss k*(2*k))*(2*k)) := by
      exact mul_le_mul hh (mul_le_mul
        (mul_le_mul (overhead_bound k hk).1 hh (by positivity)
          (mul_nonneg (by norm_num) (loss_nonneg k))) hh' (by positivity)
            (mul_nonneg (mul_nonneg (by norm_num) (loss_nonneg k)) (by positivity)))
              (by positivity) (by positivity)
    _ = 56/(k:ℝ)^2 := by unfold loss; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hp (by nlinarith)

private theorem tail_bound (k : ℕ) (hk : 1 ≤ (k:ℝ)) :
    ((k:ℝ)+1)*levelTail k ≤ 24*(1/16:ℝ)^k := by
  have ht := tail_nonneg k
  have ho := overhead_nonneg k
  have hh : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast (show k+1 ≤ 2^k from Nat.lt_two_pow_self)
  unfold levelTail
  calc
    _ ≤ (2:ℝ)^k * (2^k * (8*(3*tail k))) :=
      mul_le_mul hh (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (overhead_bound k hk).2 (by positivity))
        (by positivity)) (by positivity) (by positivity)
    _ = 24 * ((2:ℝ)*2*(2⁻¹)^6)^k := by
      unfold tail
      rw [mul_pow,mul_pow,← pow_mul]
      ring
    _ = _ := by norm_num

theorem level_budget :
    ∀ᶠ k : ℕ in atTop, levelFactor k ^ (k+1) ≤ 2 ∧ ((k:ℝ)+1)*levelTail k ≤ 1 := by
  have hf : Tendsto (fun k : ℕ ↦ 56/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ ↦ 24*(1/16:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num)).const_mul 24
  filter_upwards [eventually_ge_atTop 1,
    hf.eventually_lt_const (Real.log_pos (by norm_num : (1:ℝ) < 2)),
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with k hk h₁ h₂
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact ⟨(factor_bound k hu).trans ((exp_le_exp.mpr h₁.le).trans_eq (exp_log (by norm_num))),
    (tail_bound k hu).trans h₂.le⟩

variable {d : ℕ} {P G : ProbabilityMeasure (VectorD d)}

theorem priced_smoothed (hc : ∀ᶠ k : ℕ in atTop, Smooth.LocalPrice P G k)
    (hg : CenteredLaw (G : Measure (VectorD d))) :
    ∀ᶠ k : ℕ in atTop, ∀ g : ℝ, Near 2 1 (smoothed P G k g) (smoothed G G k g) := by
  filter_upwards [hc,level_budget] with k hk hb
  intro g
  have ht := gain_priced (m := k) (d := d) g
  have hn := (ht.toTest.blur G k).comp (raw_measurable d k)
  exact (smoothed_near hk hg g).mono hb.1 hb.2 (by norm_num)
    (mul_nonneg (by positivity) (levelTail_nonneg k)) (hn.avg_nonneg _) (hn.avg_nonneg _)

#print axioms priced_smoothed
end
end KiwiLean.P5d.Hybrid
