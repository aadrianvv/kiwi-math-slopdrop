import KiwiLean.R398.PolygonAsymptotic
import Mathlib.Analysis.Real.Pi.Bounds

/-! Squeezing with the finite grid tests gives a positive prefactor, and
a uniform finite-scale bound ready for a logarithmically growing net. -/

namespace KiwiLean.R398

open Filter MeasureTheory Real
open KiwiLean.R404.Triangular
open scoped Topology
noncomputable section

def bump (n : ℕ) : ℝ := gridFactor n (n^2)

theorem one_le_bump {n : ℕ} (hn : 2 ≤ n) : 1 ≤ bump n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  apply (le_div_iff₀ hc).2
  rw [one_mul]
  have hs := shrink_le_one n
  have hp : (0:ℝ) ≤ 2/(↑(n^2):ℝ) := by positivity
  linarith

theorem bump_pos {n : ℕ} (hn : 2 ≤ n) : 0 < bump n := zero_lt_one.trans_le (one_le_bump hn)

theorem bump_le_three {n : ℕ} (hn : 2 ≤ n) : bump n ≤ 3 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  have hd : (4:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  apply (div_le_iff₀ hc).2
  push_cast
  have hh : 2/(n:ℝ)^2 ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith [shrink_ge_half hn]

theorem bump_sub_one {n : ℕ} (hn : 2 ≤ n) : bump n-1 ≤ 8/(n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hc : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  have he : bump n-1 = (1-shrink n+2/(n:ℝ)^2)/shrink n := by
    unfold bump gridFactor
    push_cast
    field_simp
    ring
  have hπ : π^2 ≤ 16 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  have h1 : 1 - shrink n ≤ 2/(n:ℝ)^2 := by
    refine (one_sub_shrink_le n).trans ?_
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  rw [he]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ 4/(n:ℝ)^2 := by linarith [show (4:ℝ)/(n:ℝ)^2 = 2/(n:ℝ)^2+2/(n:ℝ)^2 by ring]
    _ = (8/(n:ℝ)^2)*(1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (shrink_ge_half hn) (by positivity)

theorem one_le_bump_power {n : ℕ} (hn : 2 ≤ n) : 1 ≤ bump n^oneArmExponent :=
  Real.one_le_rpow (one_le_bump hn) oneArmExponent_pos.le

theorem bump_power_le {n : ℕ} (hn : 2 ≤ n) : bump n^oneArmExponent ≤ bump n :=
  Real.rpow_le_self_of_one_le (one_le_bump hn) oneArmExponent_le_one

def scaledGrid (μ : Measure Config) (n : ℕ) (r : ℝ) : ℝ :=
  r ^ oneArmExponent * μ.real (gridEvent n (n^2) r)

theorem grid_le_diameter (μ : Measure Config) [IsFiniteMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) : scaledGrid μ n r ≤ scaledDiameter μ r :=
  mul_le_mul_of_nonneg_left
    (measureReal_mono (gridEvent_subset_diameterEvent (by positivity) hr)) (Real.rpow_nonneg hr.le _)

theorem diameter_le_scaledGrid (μ : Measure Config) [IsFiniteMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    {r : ℝ} (hr : 0 < r) :
    scaledDiameter μ r ≤ bump n^oneArmExponent * scaledGrid μ n (r/bump n) := by
  have hb := bump_pos hn
  have hp := div_pos hr hb
  have hsub := diameterEvent_subset_gridEvent hn (J := n^2) (by positivity) hp
  change diameterEvent (bump n*(r/bump n)) ⊆ _ at hsub
  rw [mul_div_cancel₀ _ hb.ne'] at hsub
  have he : r^oneArmExponent = bump n^oneArmExponent * (r/bump n)^oneArmExponent := by
    rw [← Real.mul_rpow hb.le hp.le,mul_div_cancel₀ _ hb.ne']
  calc
    _ ≤ r^oneArmExponent * μ.real (gridEvent n (n^2) (r/bump n)) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.rpow_nonneg hr.le _)
    _ = _ := by unfold scaledGrid; rw [he,mul_assoc]

namespace PolygonAsymptotic

variable {μ : Measure Config} [IsProbabilityMeasure μ] (A : PolygonAsymptotic μ)

def gridCoeff (n : ℕ) : ℝ := gridCoefficient (n^2) (A.coefficient n)

theorem exists_prefactor :
    ∃ c : ℝ, 0 < c ∧ Tendsto (scaledDiameter μ) atTop (𝓝 c) ∧
      ∀ n : ℕ, 2 ≤ n → A.gridCoeff n ≤ c ∧ c ≤ bump n^oneArmExponent * A.gridCoeff n := by
  let f := scaledDiameter μ
  let l := liminf f atTop
  let u := limsup f atTop
  obtain ⟨l₀,u₀,hl₀,hlu⟩ := A.eventually_comparable
  have hflo : IsBoundedUnder (· ≥ ·) atTop f := ⟨l₀,hlu.mono (fun _ h => h.1)⟩
  have hfu : IsBoundedUnder (· ≤ ·) atTop f := ⟨u₀,hlu.mono (fun _ h => h.2)⟩
  have hl : 0 < l := hl₀.trans_le (le_liminf_of_le hfu.isCoboundedUnder_flip
    (hlu.mono fun _ h => h.1))
  have h₀ : l ≤ u := liminf_le_limsup hfu hflo
  have hgrid (n : ℕ) (hn : 2 ≤ n) : A.gridCoeff n ≤ l ∧ u ≤ bump n^oneArmExponent * A.gridCoeff n := by
    have hg : Tendsto (scaledGrid μ n) atTop (𝓝 (A.gridCoeff n)) :=
      A.grid_tendsto hn (by positivity)
    have hg' : Tendsto (fun r : ℝ => bump n^oneArmExponent * scaledGrid μ n (r/bump n))
        atTop (𝓝 (bump n^oneArmExponent * A.gridCoeff n)) :=
      tendsto_const_nhds.mul (hg.comp (tendsto_id.atTop_div_const (bump_pos hn)))
    constructor
    · have hcomp := liminf_le_liminf
        ((eventually_gt_atTop (0:ℝ)).mono fun _ hr => grid_le_diameter μ hn hr)
        hg.isBoundedUnder_ge hfu.isCoboundedUnder_flip
      rwa [hg.liminf_eq] at hcomp
    · have hcomp := limsup_le_limsup
        ((eventually_gt_atTop (0:ℝ)).mono fun _ hr => diameter_le_scaledGrid μ hn hr)
        hflo.isCoboundedUnder_le hg'.isBoundedUnder_le
      rwa [hg'.limsup_eq] at hcomp
  have hdiff : ∀ n : ℕ, 2 ≤ n → u-l ≤ 8*l/(n:ℝ)^2 := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := hgrid n hn
    have hk : u ≤ bump n * l := calc
      _ ≤ bump n^oneArmExponent * A.gridCoeff n := h₂
      _ ≤ bump n^oneArmExponent * l := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg (bump_pos hn).le _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (bump_power_le hn) hl.le
    have he := mul_le_mul_of_nonneg_right (bump_sub_one hn) hl.le
    linarith [show (8/(n:ℝ)^2)*l = 8*l/(n:ℝ)^2 by ring]
  have hEq : u = l := by
    have hconv : Tendsto (fun n : ℕ => 8*l/(n:ℝ)^2) atTop (𝓝 0) := by
      have hh := Filter.Tendsto.const_div_atTop
        ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))) (8*l)
      exact hh
    exact le_antisymm (sub_nonpos.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hconv
      ((eventually_ge_atTop (2:ℕ)).mono hdiff))) h₀
  refine ⟨l,hl,tendsto_of_liminf_eq_limsup rfl hEq hfu hflo,fun n hn => ?_⟩
  simpa only [hEq] using hgrid n hn

omit [IsProbabilityMeasure μ] in
theorem gridCoeff_error {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    (bounds : A.gridCoeff n ≤ c ∧ c ≤ bump n^oneArmExponent * A.gridCoeff n) :
    |A.gridCoeff n-c| ≤ 8*c/(n:ℝ)^2 := by
  have h₁ := bounds.2.trans (mul_le_mul_of_nonneg_left bounds.1
    (Real.rpow_nonneg (bump_pos hn).le oneArmExponent))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (bump_power_le hn) hc.le)
  have h₃ := mul_le_mul_of_nonneg_right (bump_sub_one hn) hc.le
  rw [abs_of_nonpos (sub_nonpos.mpr bounds.1)]
  have h₄ : c ≤ A.gridCoeff n+(bump n-1)*c := by
    have hl := bounds.2
    have ht : (bump n^oneArmExponent-1)*A.gridCoeff n ≤ (bump n-1)*c := by
      calc
        _ ≤ (bump n^oneArmExponent-1)*c :=
          mul_le_mul_of_nonneg_left bounds.1 (sub_nonneg.mpr (one_le_bump_power hn))
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [bump_power_le hn]) hc.le
    linarith
  linarith [show (8/(n:ℝ)^2)*c = 8*c/(n:ℝ)^2 by ring]

theorem finiteScale_error {c r : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n)
    (bounds : A.gridCoeff n ≤ c ∧ c ≤ bump n^oneArmExponent * A.gridCoeff n)
    (hr : (↑(n^2):ℝ)*A.scale*bump n ≤ r) :
    |scaledDiameter μ r-c| ≤ 8*c/(n:ℝ)^2 +
      A.gridError n (n^2) r + bump n^oneArmExponent*A.gridError n (n^2) (r/bump n) := by
  have hp : 0 < (↑(n^2):ℝ)*A.scale := mul_pos (by positivity) (by linarith [A.scale_ge_one])
  have hb := bump_pos hn
  have hr' : 0 < r := (mul_pos hp hb).trans_le hr
  have hs : (↑(n^2):ℝ)*A.scale ≤ r := by
    calc
      _ ≤ _ := le_mul_of_one_le_right hp.le (one_le_bump hn)
      _ ≤ _ := hr
  have hu : (↑(n^2):ℝ)*A.scale ≤ r/bump n := (le_div_iff₀ hb).2 hr
  have hlG := abs_le.mp (A.grid_bound hn (J := n^2) (by positivity) hs)
  have huG := abs_le.mp (A.grid_bound hn (J := n^2) (by positivity) hu)
  change -A.gridError n (n^2) r ≤ scaledGrid μ n r-A.gridCoeff n ∧ _ at hlG
  change _ ∧ scaledGrid μ n (r/bump n)-A.gridCoeff n ≤
    A.gridError n (n^2) (r/bump n) at huG
  have hg := abs_le.mp (A.gridCoeff_error hc hn bounds)
  have hl := grid_le_diameter μ hn hr'
  have hu := diameter_le_scaledGrid μ hn hr'
  have hupper := mul_le_mul_of_nonneg_left huG.2 (Real.rpow_nonneg hb.le oneArmExponent)
  have hmul := mul_le_mul_of_nonneg_right (bump_sub_one hn) hc.le
  have hbc : bump n^oneArmExponent * A.gridCoeff n-c ≤ 8*c/(n:ℝ)^2 := by
    have hh := mul_le_mul_of_nonneg_left bounds.1 (Real.rpow_nonneg hb.le oneArmExponent)
    have he := mul_le_mul_of_nonneg_right (bump_power_le hn) hc.le
    linarith [show (8/(n:ℝ)^2)*c = 8*c/(n:ℝ)^2 by ring]
  have he₁ : 0 ≤ A.gridError n (n^2) r := by unfold gridError; have := A.error_nonneg; positivity
  have he₂ : 0 ≤ A.gridError n (n^2) (r/bump n) := by
    unfold gridError; have := A.error_nonneg; positivity
  have he₃ := mul_nonneg (Real.rpow_nonneg hb.le oneArmExponent) he₂
  apply abs_le.mpr
  constructor
  · linarith [hlG.1,hg.1]
  · linarith [show bump n^oneArmExponent * (scaledGrid μ n (r/bump n)-A.gridCoeff n) =
      bump n^oneArmExponent * scaledGrid μ n (r/bump n) -
      bump n^oneArmExponent * A.gridCoeff n by ring]

end PolygonAsymptotic
end
end KiwiLean.R398
