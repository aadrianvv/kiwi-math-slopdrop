import KiwiLean.R033.PowerShellTails
import KiwiLean.R033.PhysicalNearTighten

/-! A continuous cutoff of the summable comparison wall. Its cost
only involves the tail of the series, regardless of interval length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology

def interiorCut (s c p D : ℝ) (J : ℕ) (t : ℝ) : ℝ :=
  min 1 (max 0 (nearEnd s c t - J)) * powerCoat s c p D t

theorem interiorCut_cont (s c p D : ℝ) (J : ℕ) : Continuous (interiorCut s c p D J) := by
  apply Continuous.mul _ (powerCoat_cont ..)
  unfold nearEnd
  fun_prop

theorem interiorCut_bounds {p D : ℝ} (pn : 0 ≤ p) (dn : 0 ≤ D)
    (s c : ℝ) (J : ℕ) (t : ℝ) :
    interiorCut s c p D J t ∈ Icc 0 (cutShellPrice p D J (nearZone t s c)) := by
  have en : 0 ≤ nearEnd s c t := nearEnd_nonneg ..
  have kn : 0 ≤ powerCoat s c p D t := div_nonneg dn (by positivity)
  have tail : 0 ≤ cutShellPrice p D J (nearZone t s c) := by
    unfold cutShellPrice
    split
    · exact shellPrice_nonneg dn p _
    · exact le_rfl
  constructor
  · exact mul_nonneg (le_min zero_le_one (le_max_left ..)) kn
  by_cases close : nearEnd s c t ≤ J
  · simpa only [interiorCut,max_eq_left (sub_nonpos.mpr close),min_eq_right zero_le_one,
      zero_mul] using tail
  have zone : J ≤ nearZone t s c :=
    le_min (Nat.le_floor ((le_of_not_ge close).trans (min_le_left ..)))
      (Nat.le_floor ((le_of_not_ge close).trans (min_le_right ..)))
  have gap : (nearZone t s c:ℝ) ≤ nearEnd s c t :=
    le_min ((Nat.cast_le.mpr (min_le_left ..)).trans (Nat.floor_le (abs_nonneg _)))
      ((Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (abs_nonneg _)))
  refine (mul_le_of_le_one_left kn (min_le_left ..)).trans ?_
  rw [cutShellPrice,ite_eq_left zone]
  apply div_le_div_of_nonneg_left dn (by positivity)
  exact rpow_le_rpow (by positivity) (by linarith only [gap]) pn

theorem interior_power_eventually {η : ℝ} (ep : 0 < η) (p L : ℝ) :
    ∀ᶠ u : ℝ in atTop, L * exp (-η*u) * (1+u)^p < 1 := by
  have E := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p η ep
  have T : Tendsto (fun u : ℝ => L * exp (-η*u) * (1+u)^p) atTop (𝓝 0) := by
    have H := (E.comp (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id)).const_mul (L*exp η)
    rw [mul_zero] at H
    refine H.congr fun u => ?_
    change L * exp η * ((1+u)^p*exp (-η*(1+u))) = _
    rw [show -η*u = η + -η*(1+u) by ring, exp_add]
    ring
  exact T.eventually (gt_mem_nhds zero_lt_one)

theorem interiorCut_far {p L η C s c t : ℝ} {J : ℕ} (ht : t ∈ Icc (s+J+1) (c-J-1))
    (large : ∀ u : ℝ, (J:ℝ) ≤ u → L * exp (-η*u) * (1+u)^p < 1) :
    let d := min (t-s) (c-t)
    L * exp (-η*d) - interiorCut s c p (C+1) J t < -(C/(1+d)^p) := by
  intro d
  have a : 1 ≤ d-J := le_sub_iff_add_le.mpr
    (le_min (by linarith only [ht.1]) (by linarith only [ht.2]))
  have dn : 0 ≤ d := by linarith only [a,Nat.cast_nonneg (α:=ℝ) J]
  have E : nearEnd s c t = d := by
    rw [nearEnd,abs_of_nonneg (dn.trans (min_le_left ..)),
      abs_of_nonpos (sub_nonpos.mpr (by linarith [show d ≤ c-t from min_le_right ..])),neg_sub]
  rw [interiorCut,powerCoat,E,max_eq_right (zero_le_one.trans a),min_eq_left a,one_mul]
  have bd := (lt_div_iff₀ (by positivity : 0 < (1+d)^p)).mpr (large d (by linarith))
  rw [add_div]
  linarith only [bd]

#print axioms interiorCut_bounds
#print axioms interiorCut_far
end KiwiLean.R033
