import KiwiLean.R007.CarrierBins

/-! # Squaring the central buffered count at the correct charge scale -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT BlockFourier

def radius (K : ℝ) (m : ℕ) := K * sqrt (m.sqrt:ℝ) * m.sqrt

private theorem scale_carrier {C c K : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hk : K^2 = 2 + 6*energyFactor C/c) {m : ℕ} (hm : 0 < m) (h : PriceAt m C)
    (hcen : c * partCount m ≤ centralCard m) :
    partCount m ≤ (2*K/c) * sqrt (m.sqrt:ℝ) * Fintype.card (carrier m (radius K m)) := by
  let r := (m.sqrt:ℝ)
  let A := radius K m
  have hr : 1 ≤ r := by
    unfold r
    exact_mod_cast (show 1 ≤ m.sqrt from Nat.sqrt_pos.mpr hm)
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hD := energyFactor_nonneg hC
  have hA : 0 < A := by change 0 < K * sqrt r * r; positivity
  have he : A^2 = K^2 * r^3 := by
    unfold A radius r
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hh : r^2 ≤ A^2 := by
    rw [he,hk]
    have hl : 1 ≤ 2 + 6*energyFactor C/c := by
      linarith [div_nonneg (mul_nonneg (show (0:ℝ) ≤ 6 by norm_num) hD) hc.le]
    exact (show r^2 ≤ r^3 by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr)]).trans
      (le_mul_of_one_le_left (by positivity) hl)
  have h1 := mul_le_mul_of_nonneg_right hcen (sub_nonneg.mpr hh)
  have h2 := energy_at_root hC hm h
  have h3 : c * partCount m * (A^2/2) ≤ centralCard m * (A^2-r^2) -
      3 * ∑ u : atArea m, energy (weightedStep u) := by
    have hf : c*A^2 = (2*c+6*energyFactor C)*r^3 := by
      rw [he,hk]; field_simp
    have hp' := mul_nonneg (mul_pos hc (partCount_pos m)).le
      (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr))
    change _ ≤ partCount m * energyFactor C * r^3 at h2
    nlinarith only [h1,h2,hp',congrArg (fun x => partCount m*x) hf]
  have h4 := (mul_le_mul_of_nonneg_left h3 hp.le).trans (carrier_average m hA.le)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ (show 0 < r*(A^2/2) by positivity)
  change _ ≤ _ * (2*K*sqrt r*Fintype.card (carrier m A))
  have he' : K * sqrt r * r = A := rfl
  convert h4 using 1
  · ring
  · linear_combination A^2 * (Fintype.card (carrier m A):ℝ) * he'

def slotCost (K : ℝ) :=
  (2*sqrt (2/sqrt (continuumArea b))+3)*(K+2)

private theorem side_slot_bound {m : ℕ} (hm : 0 < m) :
    (⌈2*sqrt (temperature m)⌉₊:ℝ)+2 ≤
      (2*sqrt (2/sqrt (continuumArea b))+3)*sqrt (m.sqrt:ℝ) := by
  have ha := continuum_area_at_center_pos
  have hr : 1 ≤ (m.sqrt:ℝ) := by exact_mod_cast (show 1 ≤ m.sqrt from Nat.sqrt_pos.mpr hm)
  have hs : 1 ≤ sqrt (m.sqrt:ℝ) := Real.one_le_sqrt.mpr hr
  have hu : m ≤ 4*m.sqrt^2 := by
    have hh := Nat.sqrt_pos.mpr hm
    nlinarith [Nat.lt_succ_sqrt' m]
  have ht : temperature m ≤ 2/sqrt (continuumArea b) * m.sqrt := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sqrt_pos.mpr ha)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt ha.le,temperature_size m hm,mul_pow]
    norm_num
    exact_mod_cast hu
  have h := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_mul (by positivity)] at h
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*sqrt (temperature m) by positivity)]

private theorem charge_slot_bound {m : ℕ} (hm : 0 < m) {K : ℝ} (hk : 0 < K) :
    (⌈radius K m / (m.sqrt:ℝ)⌉₊:ℝ)+1 ≤ (K+2)*sqrt (m.sqrt:ℝ) := by
  have hr : 1 ≤ (m.sqrt:ℝ) := by exact_mod_cast (show 1 ≤ m.sqrt from Nat.sqrt_pos.mpr hm)
  rw [radius,mul_div_cancel_right₀ _ (zero_lt_one.trans_le hr).ne']
  linarith [Nat.ceil_lt_add_one (show 0 ≤ K*sqrt (m.sqrt:ℝ) by positivity),Real.one_le_sqrt.mpr hr]

theorem ordered_carrier_count {C c K : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 0 < K)
    (hk : K^2 = 2 + 6*energyFactor C/c) {m n r : ℕ} (hm : 0 < m) (hr : m+r=n)
    (hl : 2*m.sqrt ≤ r) (h : PriceAt m C) (hcen : c * partCount m ≤ centralCard m) :
    partCount m ^ 2 ≤ ((2*K/c)^2 * slotCost K) * n * Nat.card (Ordered n) := by
  have he := pow_le_pow_left₀ (partCount_pos m).le (scale_carrier hc hC hK hk hm h hcen) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at he
  have hp := carrier_pairs hm hr hl (radius K m)
  have hp' := (Nat.cast_le (α:=ℝ)).mpr hp
  push_cast at hp'
  have hs := mul_le_mul (side_slot_bound hm) (charge_slot_bound hm hK) (by positivity) (by positivity)
  rw [mul_mul_mul_comm _ (sqrt _) _ (sqrt _),← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  have hz : (m.sqrt:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast (Nat.sqrt_le' m).trans (by omega : m ≤ n)
  have hs' : 0 ≤ slotCost K := by unfold slotCost; positivity
  refine he.trans ((mul_le_mul_of_nonneg_left
    (hp'.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))) (by positivity)).trans ?_)
  change _ * (slotCost K * (m.sqrt:ℝ) * _) ≤ _
  convert mul_le_mul_of_nonneg_right hz
    (show 0 ≤ (2*K/c)^2 * slotCost K * Nat.card (Ordered n) by positivity) using 1 <;> ring

#print axioms ordered_carrier_count
end KiwiLean.R007.Switch
