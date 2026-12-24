import KiwiLean.S0005.CutDrift

/-! # Upper bounds on avoiding a small disk for a long time -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set
set_option autoImplicit false

variable {a b s t T M : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ} {A B : Set Ω}

theorem top_test (ha : 0 < a) (hb : a ≤ b) (z : ℂ) :
    test a b z ≤ log (b/a) + 1 := by
  have one (u : ℝ) (hu : a ≤ u) : pot a u z ≤ log (u/a) := by
    simpa using pot_upper ha hu (z:=z) (le_refl 0) (by rw [mul_zero]; exact sq_nonneg _)
  have f := one (2*a) (by linarith)
  rw [mul_div_cancel_right₀ _ ha.ne'] at f
  exact add_le_add (one b hb) (f.trans (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

private theorem visit_steps (h : Brownian μ W) (ha : 0 < a) (hs : 0 ≤ s)
    (hst : s ≤ T) (ht : T ≤ 1) (hm : M = log ((2*a+T)/a) + 1) (m : 2 ≤ M)
    (p : Past W s A) (sub : B ⊆ A)
    (safe : ∀ ω ∈ B, ∀ u ∈ Icc s T, 48*a ≤ ‖W u ω‖^2)
    (n : ℕ) (len : T-s ≤ n*a) :
    (∫ ω in A, test a (2*a+T-s) (W s ω) - M ∂μ) ≤ μ.real B * (2-M) := by
  have basic (u : ℝ) (hu : u ≤ T) : a ≤ 2*a+T-u := by linarith
  have fi (u : ℝ) (hu : u ≤ T) :
      Integrable (fun ω => test a (2*a+T-u) (W u ω) - M) μ :=
    (test_int h ha (basic u hu) u).sub (integrable_const M)
  induction n generalizing A s with
  | zero =>
    have eq : s = T := by simp at len; linarith
    subst s
    apply le_trans _ (mul_le_mul_of_nonpos_right (measureReal_mono sub) (sub_nonpos.mpr m))
    conv_rhs => rw [← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on (fi T le_rfl).integrableOn (integrable_const _).integrableOn (p.meas h)
    intro ω _
    have est := top_test ha (basic T le_rfl) (W T ω)
    rw [add_sub_cancel_right,mul_div_cancel_right₀ _ ha.ne'] at est
    rw [add_sub_cancel_right]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  | succ n ih =>
    by_cases eq : s = T
    · exact ih hs hst p sub safe (by rw [eq,sub_self]; positivity)
    let u := min T (s+a)
    have su : s < u := lt_min (lt_of_le_of_ne hst eq) (by linarith)
    have ut : u ≤ T := min_le_left ..
    have short : u-s ≤ a := by linarith [show u ≤ s+a from min_le_right ..]
    have l : T-u ≤ n*a := by
      push_cast at len
      unfold u
      rcases le_total T (s+a) with e | e
      · rw [min_eq_left e,sub_self]; positivity
      rw [min_eq_right e]
      linarith
    have neg (ω : Ω) (_ : ‖W s ω‖^2 < 48*a) :
        test a (2*a+T-s) (W s ω) - M ≤ 0 := by
      have j := basic s hst
      rw [hm]
      exact sub_nonpos.mpr ((top_test ha j _).trans (add_le_add_left
        (Real.log_le_log (div_pos (ha.trans_le j) ha)
          (div_le_div_of_nonneg_right (by linarith) ha.le)) _))
    apply (clip h (fi s hst) p neg).trans
    have q := p.check hs (48*a)
    apply le_trans _ (ih (hs.trans su.le) ut (q.later su.le)
      (fun ω hw => ⟨sub hw,safe ω hw s ⟨le_rfl,hst⟩⟩)
      (fun ω hw v hv => safe ω hw v ⟨su.le.trans hv.1,hv.2⟩) l)
    rw [integral_sub (test_int h ha (basic s hst) s).integrableOn (integrable_const _),
      integral_sub (test_int h ha (basic u ut) u).integrableOn (integrable_const _)]
    exact sub_le_sub (test_step h ha (by linarith) hs su (ut.trans ht) short q
      (fun _ hw => hw.2)) le_rfl

theorem avoid_upper (h : Brownian μ W) (ha : 0 < a) (hs : 0 ≤ s)
    (hst : 2*s ≤ T) (ht : T ≤ 1) {L k : ℝ} (lp : 0 ≤ L) (ll : L ≤ log (T/a) - 1)
    (p : Past W s A) (sub : B ⊆ A) (start : ∀ ω ∈ A, ‖W s ω‖^2 ≤ 2*(k*a))
    (safe : ∀ ω ∈ B, ∀ u ∈ Icc s T, 48*a ≤ ‖W u ω‖^2) :
    μ.real B * L ≤ μ.real A * (2+k) := by
  let M := log ((2*a+T)/a) + 1
  have tp : 0 < T := by
    rcases (show 0 ≤ T by linarith).eq_or_lt with he | he
    · rw [← he,zero_div,log_zero] at ll
      linarith
    exact he
  have low : L ≤ M-2 := by
    have e := Real.log_le_log (div_pos tp ha)
      (div_le_div_of_nonneg_right (show T ≤ 2*a+T by linarith) ha.le)
    unfold M
    linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((T-s)/a)
  have bd := visit_steps h ha hs (by linarith) ht (show M = _ from rfl) (by linarith)
    p sub safe n ((div_lt_iff₀ ha).mp hn).le
  have b : a ≤ 2*a+T-s := by linarith
  have init : μ.real A * (-(2+k)) ≤ ∫ ω in A, test a (2*a+T-s) (W s ω) - M ∂μ := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine setIntegral_mono_on (integrable_const _).integrableOn
      ((test_int h ha b s).sub (integrable_const _)).integrableOn (p.meas h) ?_
    intro ω hw
    have l := pot_lower ha b (start ω hw)
    rw [mul_div_cancel_right₀ _ ha.ne'] at l
    have e := Real.log_le_log (div_pos (by positivity : 0 < 2*a+T) ha)
      (show (2*a+T)/a ≤ 2*((2*a+T-s)/a) by rw [← mul_div_assoc]; gcongr; linarith)
    rw [log_mul (by norm_num) (div_pos (ha.trans_le b) ha).ne'] at e
    unfold test M
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      pot_nonneg ha (show a ≤ 2*a by linarith) (W s ω)]
  linarith only [init,bd,mul_le_mul_of_nonneg_left low (show 0 ≤ μ.real B from measureReal_nonneg)]

#print axioms avoid_upper
end KiwiLean.S0005.Cut
