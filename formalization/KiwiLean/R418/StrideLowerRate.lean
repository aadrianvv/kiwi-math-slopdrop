import KiwiLean.R418.GrowthLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! R418 §4. Polynomial factors have no effect on a root-growth lower
bound, even when the shuffle provides estimates only at multiples of a
fixed stride plus a fixed offset. The lower rate is the full liminf, not
a liminf along a preferred progression. -/
namespace KiwiLean.R418

open Filter
open scoped Topology NNReal ENNReal

/-- A fixed polynomial cannot hide a strictly larger exponential base on
any cofinal subsequence. -/
private theorem le_of_frequent_poly_exp {u v C : ℝ} (hv : 0 < v) (p : ℕ)
    (h : ∃ᶠ k : ℕ in atTop, u^k ≤ C * (k:ℝ)^p * v^k) : u ≤ v := by
  by_contra! hlt
  have hr : 1 < u/v := (one_lt_div hv).2 hlt
  have ht : Tendsto (fun k : ℕ => C * ((k:ℝ)^p / (u/v)^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_const_div_const_pow_of_one_lt p hr)
  have he := (tendsto_order.1 ht).2 1 zero_lt_one
  obtain ⟨k,hk,hsk⟩ := (h.and_eventually he).exists
  have hk' : (u/v)^k ≤ C * (k:ℝ)^p := by
    rw [div_pow,div_le_iff₀ (pow_pos hv k)]; exact hk
  change C * ((k:ℝ)^p / (u/v)^k) < 1 at hsk
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) k),one_mul] at hsk
  exact (not_lt_of_ge hk') hsk

/-- Cofinal terms of the full sequence can always be taken in intervals
of width L following k*L+b, with k arbitrarily large. -/
private theorem frequent_arithmetic_blocks {P : ℕ → Prop} (h : ∃ᶠ m : ℕ in atTop, P m)
    {L : ℕ} (hL : 0 < L) (b : ℕ) :
    ∃ᶠ k : ℕ in atTop, ∃ j < L, P (k*L+b+j) := by
  apply frequently_atTop.2
  intro k
  obtain ⟨m,hm,hpm⟩ := frequently_atTop.1 h (k*L+b)
  refine ⟨(m-b)/L,(Nat.le_div_iff_mul_le hL).2 (by omega),(m-b)%L,Nat.mod_lt _ hL,?_⟩
  have e := Nat.div_add_mod (m-b) L
  rw [Nat.mul_comm L ((m-b)/L)] at e
  have : (m-b)/L*L+b+(m-b)%L=m := by omega
  rwa [this]

/-- Quantitative lower-rate bridge shared by labelled and unlabelled
shuffle estimates. The input is the finite counting inequality after
bounded-gap interpolation. For every r approached by the full sequence
on its exponential scale, the local colour count s is at most H*r^L. -/
theorem shuffle_bound_of_frequent_radius (a : ℕ → ℝ) {s C H r : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) (hr : 0 < r) {L : ℕ} (hL : 0 < L) (b p : ℕ)
    (lower : ∀ k j : ℕ, 0 < k → j < L → s^k ≤ C*(k:ℝ)^p * H^k * a (k*L+b+j))
    (small : ∃ᶠ m : ℕ in atTop, a m ≤ r^m) : s ≤ H*r^L := by
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  have hRr : r ≤ R := le_max_right _ _
  have bound (j : ℕ) (hj : j < L) : r^(b+j) ≤ R^(b+L) :=
    (pow_le_pow_left₀ hr.le hRr _).trans (pow_le_pow_right₀ hR (Nat.add_le_add_left hj.le _))
  apply le_of_frequent_poly_exp (C := C * R^(b+L)) (mul_pos hH (pow_pos hr L)) p
  apply ((frequent_arithmetic_blocks small hL b).and_eventually (eventually_gt_atTop 0)).mono
  rintro k ⟨⟨j,hj,hsmall⟩,hk⟩
  calc s^k ≤ C*(k:ℝ)^p * H^k * a (k*L+b+j) := lower k j hk hj
       _ ≤ C*(k:ℝ)^p * H^k * r^(k*L+b+j) := mul_le_mul_of_nonneg_left hsmall (by positivity)
       _ = (C*(k:ℝ)^p * (H*r^L)^k) * r^(b+j) := by
         rw [show k*L+b+j = L*k+(b+j) by ring,pow_add,pow_mul,mul_pow]; ring
       _ ≤ (C*(k:ℝ)^p * (H*r^L)^k) * R^(b+L) :=
         mul_le_mul_of_nonneg_left (bound j hj) (by positivity)
       _ = _ := by ring

/-- Reading a finite lower root rate on an arbitrary subsequence gives
arbitrarily large low coefficients, with no stride restriction. -/
theorem frequently_le_pow_of_root_liminf_lt (a : ℕ → ℝ≥0) (r : ℝ≥0)
    (h : liminf (rootRate a) atTop < (r : ℝ≥0∞)) :
    ∃ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (r:ℝ)^n := by
  have hf : ∃ᶠ n in atTop, rootRate a n < (r : ℝ≥0∞) := frequently_lt_of_liminf_lt (by isBoundedDefault) h
  apply (hf.and_eventually (eventually_gt_atTop (0 : ℕ))).mono
  rintro n ⟨hl,hn⟩
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hl' : a n ^ ((n : ℝ)⁻¹) < r := by
    simpa only [rootRate, ENNReal.coe_lt_coe,one_div] using hl
  have ha := (NNReal.rpow_inv_lt_iff hnR).1 hl'
  rw [NNReal.rpow_natCast] at ha
  exact_mod_cast ha.le

/-- After finite shuffle counting, this yields precisely a bound in terms
of the full lower exponential root rate A. Both zero and positive finite
A are covered; when A is infinite the desired bound is vacuous. -/
theorem shuffle_bound_of_liminf (a : ℕ → ℝ≥0) {s C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) {L : ℕ} (hL : 0 < L) (b p : ℕ)
    (lower : ∀ k j : ℕ, 0 < k → j < L → s^k ≤ C*(k:ℝ)^p * H^k * (a (k*L+b+j) : ℝ))
    (hfinite : liminf (rootRate a) atTop ≠ ⊤) :
    s ≤ H * ((liminf (rootRate a) atTop).toNNReal : ℝ)^L := by
  let A := (liminf (rootRate a) atTop).toNNReal
  have hc : Continuous (fun r : ℝ≥0 => H*(r:ℝ)^L) := continuous_const.mul (NNReal.continuous_coe.pow L)
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi A)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hAr : A < r := hr
  have hrr : liminf (rootRate a) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hfinite,ENNReal.coe_lt_coe]; exact hAr
  have hpos : (0:ℝ) < r := by exact_mod_cast (bot_le.trans_lt hAr : 0 < r)
  exact shuffle_bound_of_frequent_radius (fun m => (a m : ℝ)) hC hH hpos hL b p lower
    (frequently_le_pow_of_root_liminf_lt a r hrr)

end KiwiLean.R418
