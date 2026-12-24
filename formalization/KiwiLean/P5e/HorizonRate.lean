import KiwiLean.P5d.ExponentUpper

/-! Any uniform positive mass of superlinear anchored rewards along
the triadic subsequence forces the claimed Brownian exponent. The
logarithmic thinning and the dyadic rounding are harmless. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory KiwiLean.P5d Filter Real
noncomputable section

private theorem log_absorb {q r D : ℝ} (h : q < r) (hd : 0 < D) :
    ∀ᶠ N : ℕ in atTop, D * (24*log N+1) * (N:ℝ)^q < (N:ℝ)^r := by
  have hh := ((isLittleO_log_rpow_atTop (sub_pos.mpr h)).const_mul_left (26*D)).bound
    (by norm_num : (0:ℝ)<1)
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,ht.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with N he hl hn
  have hp : (0:ℝ) < N := by positivity
  have hs : 26*D*log N ≤ (N:ℝ)^(r-q) := by
    have hz : 0 < log N := by linarith
    simpa only [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 26*D*log N),
      abs_of_pos (rpow_pos_of_pos hp _),one_mul] using he
  refine (mul_lt_mul_of_pos_right (lt_of_lt_of_le ?_ hs)
    (rpow_pos_of_pos hp q)).trans_eq ?_
  · nlinarith only [hd,mul_le_mul_of_nonneg_left hl hd.le]
  · rw [← rpow_add hp,sub_add_cancel]

variable {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
  {X : Ξ → ℕ → VectorD 2} {B : ProbabilityMeasure (WalkPath 2)}
  {ε q : ℝ} {A : ℕ}

private theorem dyadic_upper (hb : BrownianMesh X μ B) (hq : gamma B < q) :
    ∀ᶠ m : ℕ in atTop, cellMean (2^m) B ≤ (↑(2^m:ℕ):ℝ)^q := by
  filter_upwards [hb.exponent.eventually_lt_const hq,eventually_gt_atTop 0] with m he hm
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hx : log (a B m) < q*m*log 2 :=
    (div_lt_iff₀ hl).mp ((div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mp he)
  change a B m ≤ _
  rw [← log_le_log_iff (zero_lt_one.trans_le (a_ge_one B m)) (by positivity),
    log_rpow (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow,← mul_assoc]
  exact hx.le

private theorem rounded_scale (A M m₀ : ℕ) (hA : 0 < A) :
    ∃ j m : ℕ, m₀ ≤ m ∧ M ≤ 2^m ∧ A*(3^j)^3 ≤ 2^m ∧ 2^m ≤ 2*A*(3^j)^3 := by
  obtain ⟨j,hj,hj',hj''⟩ := (((tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ) < 3)).eventually (eventually_ge_atTop M)).and
    (((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)).eventually
      (eventually_ge_atTop (2^m₀))).and ((tendsto_pow_atTop_atTop_of_one_lt
        (by decide : (1:ℕ) < 3)).eventually (eventually_gt_atTop 1)))).exists
  let L : ℕ := A*(3^j)^3
  have hL : 3^j ≤ L := (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ hA)
  have ht := Nat.le_pow_clog (by decide : (1:ℕ) < 2) L
  have hl := Nat.clog_pos (by decide : (1:ℕ)<2) (hj''.trans_le hL)
  refine ⟨j,Nat.clog 2 L,?_,hj.trans (hL.trans ht),ht,?_⟩
  · exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp (hj'.trans (hL.trans ht))
  · have hh := Nat.pow_pred_clog_lt_self (by decide : (1:ℕ)<2) (hj''.trans_le hL)
    rw [mul_assoc]
    exact (le_of_eq (by rw [← pow_succ',Nat.sub_add_cancel hl] :
      2 ^ Nat.clog 2 L = 2 * 2 ^ (Nat.clog 2 L - 1))).trans (Nat.mul_le_mul_left 2 hh.le)

theorem gamma_of_horizons (hb : BrownianMesh X μ B) (hA : 0 < A) (he : 0 < ε)
    (h : ∀ᶠ N : ℕ in atTop, (∃ m : ℕ, N = 2^m) → ∀ j : ℕ, A*(3^j)^3 ≤ N →
      (↑(3^j:ℕ):ℝ)^(1+ε) ≤ 256 * (24*log N+1) * cellMean N B) :
    (1+ε)/3 ≤ gamma B := by
  by_contra! hbad
  let r := (1+ε)/3
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨q,hq,hq'⟩ := exists_between hbad
  let D := (2*(A:ℝ))^r
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (dyadic_upper hb hq)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (h.and (log_absorb (r := r) hq' (by positivity : 0 < D*256)))
  obtain ⟨j,m,hm,hN,ha,hA'⟩ := rounded_scale A M m₀ hA
  obtain ⟨h₁,h₂⟩ := hM (2^m) hN
  let k : ℕ := 3^j
  have h₃ : (↑(2^m:ℕ):ℝ)^r ≤ D * (k:ℝ)^(1+ε) := by
    have hu : (↑(2^m:ℕ):ℝ) ≤ 2*(A:ℝ)*(k:ℝ)^3 := by exact_mod_cast hA'
    refine (rpow_le_rpow (by positivity) hu hr.le).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity),← rpow_natCast_mul (by positivity),
      show ((3:ℕ):ℝ)*r = 1+ε by unfold r; push_cast; ring]
  apply h₂.not_ge
  have hl := log_nonneg (show (1:ℝ) ≤ (↑(2^m:ℕ):ℝ) by exact_mod_cast
    (show 1 ≤ (2:ℕ)^m from Nat.one_le_pow _ _ (by decide)))
  refine h₃.trans ((mul_le_mul_of_nonneg_left (h₁ ⟨m,rfl⟩ j ha) hd.le).trans ?_)
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm₀ m hm) (by positivity)

#print axioms gamma_of_horizons
end
end KiwiLean.P5e.Bonus
