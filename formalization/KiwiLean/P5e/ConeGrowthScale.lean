import KiwiLean.P5e.DirectMesh

/-! Geometric interpolation of the growth scales. A fixed rescaling
of the interior direction and a logarithmic thinning lose no power. -/
namespace KiwiLean.P5e.KOrder
open Filter Real
open KiwiLean.P5e.Bonus (meshSteps)
noncomputable section

private theorem growth_spare {q r D : ℝ} (h : r < q) (hd : 0 < D) :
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

theorem growth_scale {A a p ε r : ℝ} (hA : 1 ≤ A) (ha : 1 ≤ a)
    (hp : 0 < p) (he : 0 < ε) (hr : r < (1+ε)*p/2) :
    ∀ᶠ N : ℕ in atTop, ∃ j : ℕ, let k := (3:ℕ)^j;
      A*(k:ℝ)^(2/p) ≤ N ∧
        (N:ℝ)^r < 1/128 * (meshSteps N ((k:ℝ)^(1+ε)/a):ℝ) / 2 := by
  let q := (1+ε)*p/2
  let b := (3:ℝ)^(2/p)
  have hq : 0 < q := by unfold q; positivity
  have hb : 1 < b := one_lt_rpow (by norm_num) (by positivity)
  have hA' := zero_lt_one.trans_le hA
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans hb
  let D := (A*b)^q*a
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop A,
    growth_spare (q := q) hr (by positivity : 0 < D*2048)] with N hN h
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hA').mpr hN) hb
  let k : ℕ := 3^j
  let H := (k:ℝ)^(1+ε)/a
  have hz : b^j = (k:ℝ)^(2/p) := by
    unfold b k
    rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
      ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm]
  rw [hz] at hj
  rw [pow_succ,hz] at hj'
  have hfit : A*(k:ℝ)^(2/p) ≤ N := by rw [mul_comm]; exact (le_div_iff₀ hA').mp hj
  have hu : (N:ℝ)^q ≤ D*H := by
    have hh : (N:ℝ) ≤ (A*b)*(k:ℝ)^(2/p) :=
      ((div_lt_iff₀ hA').mp hj').le.trans_eq (by ring)
    refine (rpow_le_rpow (by positivity) hh hq.le).trans_eq ?_
    unfold D H
    rw [mul_rpow (by positivity) (by positivity),← rpow_mul (Nat.cast_nonneg k),
      show 2/p*q = 1+ε by
        calc _ = (1+ε)*(p/p) := by unfold q; ring
             _ = _ := by rw [div_self hp.ne',mul_one],
      mul_assoc,mul_div_cancel₀ _ ha'.ne']
  have hl := log_nonneg (hA.trans hN)
  have hm : H ≤ (meshSteps N H:ℝ)*(8*(104*log N+1)) :=
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  refine ⟨j,hfit,?_⟩
  change (N:ℝ)^r < 1/128 * (meshSteps N H:ℝ) / 2
  by_contra! hbad
  have hb : (meshSteps N H:ℝ) ≤ 256*(N:ℝ)^r := by linarith only [hbad]
  have hh := hm.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  exact h.not_ge (hu.trans ((mul_le_mul_of_nonneg_left hh hd.le).trans_eq (by ring)))

#print axioms growth_scale
end
end KiwiLean.P5e.KOrder