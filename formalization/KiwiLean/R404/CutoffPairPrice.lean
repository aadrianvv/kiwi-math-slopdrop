import KiwiLean.R404.CutoffNeutral
import KiwiLean.R404.Dec23GPSPairFirePrice
import KiwiLean.R404.Dec23AnchoredBulkSummation

/-! # The collision price for two retained activations

The two inner tests and the surrounding annulus all carry
exponent 5/4. The resulting separation factor leaves a power
3/4 after summing over the other site. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal
open Set MeasureTheory Filter KiwiLean.R398.Arm ArmMenger Switch Shore GPSMarks Real

def FrozenOrder (K : ℝ) : Prop :=
  ∀ s t : ℕ, s < t → frozenCost half s t ≤ K*(((s:ℝ)+1)/t)^(5/4:ℝ)

theorem frozen_order {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ K : ℝ, 1 ≤ K ∧ FrozenOrder K := by
  obtain ⟨K,k1,bound⟩ := shell_power (fun _ ep => shell_step dp order ep)
  refine ⟨K,k1,?_⟩
  intro s t st
  by_cases eq : s+1 = t
  · have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
    rw [show (s:ℝ)+1 = t by exact_mod_cast eq,div_self tp.ne',Real.one_rpow,mul_one]
    exact measureReal_le_one.trans k1
  have sub : frozen 0 s t ⊆ phaseEvent 2 0 (s+1) t := by
    intro w h
    by_cases sp : s = 0
    · subst s
      exact proper_phase _ (physical_proper ((frozen_center 0 t w).mp h))
    exact neutral_dom (by omega) (by omega) w h
  apply (measureReal_mono (μ:=siteLaw half) sub).trans
  have cost := bound 0 (s+1) t (by omega) st
  rw [Nat.cast_add,Nat.cast_one] at cost
  exact cost

def pairPrice (K : ℝ) := (K * (8:ℝ)^(5/4:ℝ))^3

theorem pair_order {K : ℝ} (k1 : 1 ≤ K) (frozen : FrozenOrder K) (q : Bias)
    {i j : Site} (ne : i ≠ j) {t : ℕ} (size : 4*latticeDist i j < t) :
    ((siteLaw half).prod (siteLaw q)).real (pairFired i j t) ≤
      (q:ℝ)^2 * pairPrice K * (t:ℝ)^(-(5/4:ℝ)) * shellDistance i j^(-(5/4:ℝ)) := by
  let d := latticeDist i j
  let D := 1+(d:ℝ)
  let a := (5/4:ℝ)
  have kp := zero_lt_one.trans_le k1
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have dp : 0 < D := by unfold D;positivity
  have ap : 0 ≤ a := by norm_num [a]
  have pay : (q:ℝ)^2 * (K * (8/D)^a)^2 * (K * (8*D/(t:ℝ))^a) =
      (q:ℝ)^2 * pairPrice K * (t:ℝ)^(-a) * D^(-a) := by
    rw [div_rpow (by norm_num) dp.le,div_rpow (by positivity) tp.le,
      mul_rpow (by norm_num : (0:ℝ) ≤ 8) dp.le,rpow_neg tp.le,rpow_neg dp.le]
    change _ = _ * (K*(8:ℝ)^a)^3 * _ * _
    field_simp
  refine le_trans ?_ pay.le
  by_cases far : 4 ≤ d
  · have hp : 1 ≤ d/4 := by omega
    have pr : 0 < (↑(d/4:ℕ):ℝ) := by exact_mod_cast hp
    have short : frozenCost half 0 (d/4) ≤ K * (8/D)^a := by
      apply (frozen 0 _ hp).trans
      apply mul_le_mul_of_nonneg_left _ kp.le
      apply rpow_le_rpow (by positivity) _ ap
      rw [div_le_div_iff₀ pr dp]
      simp only [Nat.cast_zero,zero_add,one_mul,D]
      exact_mod_cast (show 1+d ≤ 8*(d/4) by omega)
    have long : frozenCost half (4*d) t ≤ K * (8*D/(t:ℝ))^a := by
      apply (frozen _ _ size).trans
      apply mul_le_mul_of_nonneg_left _ kp.le
      apply rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right _ tp.le) ap
      unfold D
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) d]
    refine (pair_fire_cost half q ne hp (by omega) (le_refl d) (by change d ≤ _;omega)
      size).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg short 2)
      (sq_nonneg _)) long measureReal_nonneg (by positivity)
  have one : 1 ≤ K * (8/D)^a :=
    one_le_mul_of_one_le_of_one_le k1 (Real.one_le_rpow ((one_le_div dp).mpr
      (by unfold D;exact_mod_cast (show 1+d ≤ 8 by omega))) ap)
  have single : frozenCost half 0 t ≤ K * (8*D/(t:ℝ))^a := by
    apply (frozen _ _ (by omega)).trans
    apply mul_le_mul_of_nonneg_left _ kp.le
    apply rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right _ tp.le) ap
    unfold D
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact (pair_fire_near half q ne t).trans
    (mul_le_mul (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ one))
      single measureReal_nonneg (by positivity))

#print axioms frozen_order
#print axioms pair_order
end KiwiLean.R404.Triangular.GPSLocal
