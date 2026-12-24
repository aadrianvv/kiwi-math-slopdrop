module

public import KiwiLean.P6a.ScalarSlope
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Antitonicity and the two-point inequality for the entropy profile. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar
open Set Real

variable {k t u b : ℝ} {h : ℝ → ℝ}

lemma H_cont (hk : 0 < k) : ContinuousOn (H k) (Icc 0 1) := by
  have hc : ContinuousOn (fun x => k+x) (Icc (0:ℝ) 1) := continuousOn_const.add continuousOn_id
  have hne (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : k+x ≠ 0 :=
    (add_pos_of_pos_of_nonneg hk hx.1).ne'
  exact (hc.log hne).sub (continuous_mul_log.continuousOn.div hc hne)

private lemma H_deriv (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (H k) (k * (-log t) / (k+t)^2) t := by
  have hn := (add_pos hk ht).ne'
  have hid := hasDerivAt_id' t
  have ha := hid.const_add k
  have hb := hid.mul (hasDerivAt_log ht.ne')
  convert (ha.log hn).sub (hb.div ha hn) using 1
  · rfl
  simp only [Pi.mul_apply]
  field_simp
  ring

private lemma X_deriv (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (X k) (-(2*k*(1-t)/(k+t)^3)) t := by
  have hid := hasDerivAt_id' t
  have ha := hid.const_add k
  convert ((hid.pow 2).const_add k).div (ha.pow 2)
    (pow_ne_zero _ (add_pos hk ht).ne') using 1
  · rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

/-- At the final segment up to y we have strict decrease inside a single
branch. On the other branches the weak inequality suffices. -/
private lemma strict_glue {f : ℝ → ℝ} {x y : ℝ}
    (loc : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      u < t → X k u < b → f (X k u) < f (X k t))
    (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) (hb : y < b) : f y < f x := by
  have hy0 := hx.trans hxy
  let k := ⌊1/y⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hy0, one_mul]; exact hy)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hl : 1/((k:ℝ)+1) < y := (one_div_lt (by positivity) hy0).mpr (Nat.lt_floor_add_one _)
  have hr : y ≤ 1/(k:ℝ) := (le_one_div hy0 hk').mpr (Nat.floor_le (one_div_nonneg.mpr hy0.le))
  let z := max x (1/((k:ℝ)+1))
  have hz : z < y := max_lt hxy hl
  have hzy : f y < f z := by
    obtain ⟨u, hu, he⟩ := param hk' ⟨hl.le, hr⟩
    obtain ⟨t, ht, he'⟩ := param hk' ⟨le_max_right _ _, hz.le.trans hr⟩
    unfold z
    rw [← he, ← he']
    apply loc k hk u hu t ht _ (he.trans_lt hb)
    exact lt_of_not_ge (fun h => hz.not_ge (he.symm.trans_le
      (((X_anti hk').antitoneOn ht hu h).trans_eq he')))
  refine hzy.trans_le (glue ?_ hx (le_max_left ..) (hz.le.trans hy) (hz.trans hb))
  intro n hn u hu t ht hut hxb
  rcases hut.eq_or_lt with rfl | h
  · exact le_rfl
  exact (loc n hn u hu t ht h hxb).le

lemma H_strict (hk : 0 < k) : StrictMonoOn (H k) (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..) (H_cont hk)
    (f' := fun t => k * (-log t) / (k+t)^2) ?_ ?_
  · rw [interior_Icc]
    exact fun _ ht => (H_deriv hk ht.1).hasDerivWithinAt
  · rw [interior_Icc]
    intro t ht
    exact div_pos (mul_pos hk (neg_pos.mpr (log_neg ht.1 ht.2)))
      (pow_pos (add_pos hk ht.1) _)

lemma H_mono (hk : 0 < k) : MonotoneOn (H k) (Icc 0 1) := (H_strict hk).monotoneOn

lemma Profile.strictAnti (p : Profile h) : StrictAntiOn h (Ioc 0 1) := by
  intro x hx y hy hxy
  refine strict_glue (b := 2) ?_ hx.1 hxy hy.2 (by linarith only [hy.2])
  intro n hn u hu t ht hut _
  rw [p n hn u hu, p n hn t ht]
  exact H_strict (Nat.cast_pos.mpr hn) hu ht hut

lemma Profile.anti (p : Profile h) : AntitoneOn h (Ioc 0 1) := p.strictAnti.antitoneOn

lemma X_domain {n : ℕ} (hn : 1 ≤ n) (ht : t ∈ Icc (0:ℝ) 1) : X n t ∈ Ioc (0:ℝ) 1 := by
  have h := X_mem (Nat.cast_pos.mpr hn) ht
  exact ⟨lt_of_lt_of_le (by positivity) h.1,
    h.2.trans ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.one_le_cast.mpr hn))⟩

/-- The derivative of the squared entropy difference divided by the
collision gap has the sign of the secant estimate. -/
private lemma quotient_rule {x y x' y' : ℝ → ℝ} {a : ℝ}
    (hx : HasDerivAt x (x' a) a) (hy : HasDerivAt y (y' a) a)
    (hy0 : y a ≠ 0) (hx0 : 0 < x a) (h : x a * y' a < 2 * x' a * y a) :
    ∃ d : ℝ, HasDerivAt (fun t => (x t)^2 / y t) d a ∧ 0 < d := by
  refine ⟨_, (hx.pow 2).div hy hy0, div_pos ?_ (sq_pos_of_ne_zero hy0)⟩
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linarith only [mul_lt_mul_of_pos_left h hx0]

private lemma branch_ratio (p : Profile h) (hb : b ∈ Ioc (0:ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hut : u < t) (hxb : X n u < b) :
    (H n u - h b)^2 / (b - X n u) < (H n t - h b)^2 / (b - X n t) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : Icc u t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu.1 ht.2
  have hpos (v : ℝ) (hv : v ∈ Icc u t) : X n v < b :=
    ((X_anti hn').antitoneOn hu (hsub hv) hv.1).trans_lt hxb
  let f := fun v => (H n v - h b)^2 / (b - X n v)
  have hc : ContinuousOn f (Icc u t) :=
    (((H_cont hn').mono hsub).sub continuousOn_const).pow 2 |>.div
      (continuousOn_const.sub ((X_cont hn').mono hsub)) (fun v hv => (sub_pos.mpr (hpos v hv)).ne')
  have hf (v : ℝ) (hv : v ∈ interior (Icc u t)) : ∃ d, HasDerivAt f d v ∧ 0 < d := by
    have hv' := interior_subset hv
    have hxv := hpos v hv'
    rw [interior_Icc] at hv
    have hv0 := hu.1.trans_lt hv.1
    have hv1 := hv.2.trans_le ht.2
    have hdiff : 0 < H n v - h b := by
      rw [← p n hn v (hsub hv')]
      exact sub_pos.mpr (p.strictAnti (X_domain hn (hsub hv')) hb hxv)
    refine quotient_rule (x' := fun v => n * (-log v) / ((n:ℝ)+v)^2)
      (y' := fun v => -(-(2*n*(1-v)/((n:ℝ)+v)^3)))
      ((H_deriv hn' hv0).sub_const (h b)) ((X_deriv hn' hv0).const_sub b)
      (sub_pos.mpr hxv).ne' hdiff ?_
    field_simp
    linarith only [p.slope_lt hn ⟨hv0, hv1⟩ hb hxv]
  have hmono : StrictMonoOn f (Icc u t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..) hc ?_
    · intro v hv
      obtain ⟨d, hd, hp⟩ := hf v hv
      rwa [hd.deriv]
  exact hmono (left_mem_Icc.mpr hut.le) (right_mem_Icc.mpr hut.le) hut

/-- The entropy inequality on two-point laws, in the form used by `mixture`. -/
theorem Profile.two_strict (p : Profile h) (a b t : ℝ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (ht : 0 < t) (ht' : t < 1) :
    h (b - t^2 * (b-a)) < t * h a + (1-t) * h b := by
  let x := b - t^2 * (b-a)
  have hax : a < x := by
    have h := mul_lt_mul_of_pos_right (pow_lt_one₀ ht.le ht' (n := 2) (by decide)) (sub_pos.mpr hab)
    unfold x
    linarith only [h]
  have hxb : x < b := sub_lt_self _ (mul_pos (by positivity) (sub_pos.mpr hab))
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨ha.trans hab, hb⟩
  have hd := sub_pos.mpr (p.strictAnti ⟨ha, hab.le.trans hb⟩ hb' hab)
  have hr : (h x - h b)^2 / (b - x) < (h a - h b)^2 / (b - a) := by
    refine strict_glue (f := fun z => (h z - h b)^2 / (b-z)) ?_ ha hax (hxb.le.trans hb) hxb
    intro k hk u hu v hv huv hxu
    rw [p k hk u hu, p k hk v hv]
    exact branch_ratio p hb' hk hu hv huv hxu
  rw [div_lt_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hab)] at hr
  have hh : h x - h b < t * (h a - h b) := by
    apply lt_of_not_ge
    intro hge
    have hsq := pow_le_pow_left₀ (mul_pos ht hd).le hge 2
    have hsq' := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr hab.le)
    rw [show b - x = t^2 * (b-a) by unfold x; ring] at hr
    linarith only [hr, hsq']
  unfold x at hh
  linarith only [hh]

theorem Profile.two (p : Profile h) (a b t : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    h (b - t^2 * (b-a)) ≤ t * h a + (1-t) * h b := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · rw [sub_self, mul_zero, sub_zero]
    linarith
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  rcases eq_or_lt_of_le ht' with rfl | ht'
  · simp
  exact (p.two_strict a b t ha hab hb ht ht').le

end KiwiLean.P6a.Scalar
