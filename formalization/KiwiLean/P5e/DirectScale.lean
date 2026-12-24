import KiwiLean.P5e.DirectMesh

/-! A triadic clock scale can be selected at every sufficiently large
mesh size. The logarithmic thinning and fixed probability only cost an
arbitrarily small power. -/
namespace KiwiLean.P5e.Bonus
open Filter Real
noncomputable section

private theorem triadic_fit {N A : ℕ} (hA : 0 < A) (hn : A ≤ N) :
    ∃ j : ℕ, A*(3^j)^3 ≤ N ∧ N ≤ 27*A*(3^j)^3 := by
  let j := Nat.log 27 (N/A)
  have he : (3^j:ℕ)^3 = 27^j := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have h₁ : 27^j ≤ N/A := Nat.pow_log_le_self _ (Nat.div_pos hn hA).ne'
  have h₂ : N/A < 27^(j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 27) _
  refine ⟨j,?_,?_⟩
  · rw [he,Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hA).mp h₁
  · rw [he]
    exact ((Nat.div_lt_iff_lt_mul hA).mp h₂).le.trans_eq (by rw [pow_succ]; ring)

private theorem spare_power {q r D : ℝ} (h : r < q) (hd : 0 < D) :
    ∀ᶠ N : ℕ in atTop, D * (104*log N+1) * (N:ℝ)^r < (N:ℝ)^q := by
  have hh := ((isLittleO_log_rpow_atTop (sub_pos.mpr h)).const_mul_left (106*D)).bound
    (by norm_num : (0:ℝ)<1)
  have ht : Tendsto (fun n : ℕ ↦ log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,ht.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with N he hl hn
  have hp : (0:ℝ) < N := by positivity
  have hs : 106*D*log N ≤ (N:ℝ)^(q-r) := by
    have hz : 0 < log N := by linarith
    simpa only [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 106*D*log N),
      abs_of_pos (rpow_pos_of_pos hp _),one_mul] using he
  refine (mul_lt_mul_of_pos_right (lt_of_lt_of_le ?_ hs)
    (rpow_pos_of_pos hp r)).trans_eq ?_
  · nlinarith only [hd,mul_le_mul_of_nonneg_left hl hd.le]
  · rw [← rpow_add hp,sub_add_cancel]

theorem direct_scale {A : ℕ} {ε r : ℝ} (hA : 0 < A) (he : 0 < ε)
    (hr : r < (1+ε)/3) :
    ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, A*(3^j)^3 ≤ N ∧
      (N:ℝ)^r < 1/128 * (meshSteps N ((↑(3^j:ℕ):ℝ)^(1+ε)):ℝ) / 2 := by
  let q := (1+ε)/3
  have hq : 0 < q := by unfold q; positivity
  let D := (27*(A:ℝ))^q
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [eventually_ge_atTop A,spare_power (q := q) hr
    (by positivity : 0 < D*2048)] with N hN h
  obtain ⟨j,hj,hj'⟩ := triadic_fit hA hN
  let k : ℕ := 3^j
  let H := (k:ℝ)^(1+ε)
  have hu : (N:ℝ)^q ≤ D*H := by
    have hh : (N:ℝ) ≤ 27*(A:ℝ)*(k:ℝ)^3 := by exact_mod_cast hj'
    refine (rpow_le_rpow (by positivity) hh hq.le).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity),← rpow_natCast_mul (by positivity),
      show ((3:ℕ):ℝ)*q = 1+ε by unfold q; push_cast; ring]
  have hl := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast
    (show 1 ≤ N from hA.trans_le hN))
  have hm : H ≤ (meshSteps N H:ℝ)*(8*(104*log N+1)) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  refine ⟨j,hj,?_⟩
  change (N:ℝ)^r < 1/128 * (meshSteps N H:ℝ) / 2
  by_contra! hbad
  have hb : (meshSteps N H:ℝ) ≤ 256*(N:ℝ)^r := by linarith only [hbad]
  have hh := hm.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  exact h.not_ge (hu.trans ((mul_le_mul_of_nonneg_left hh hd.le).trans_eq (by ring)))

#print axioms direct_scale
end
end KiwiLean.P5e.Bonus
