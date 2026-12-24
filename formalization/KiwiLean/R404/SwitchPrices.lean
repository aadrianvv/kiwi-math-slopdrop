import KiwiLean.R404.SwitchAnnuli
import KiwiLean.R404.SwitchMicro

/-! Initial critical powers from the one-site alternating law and
two fixed-aspect tests. In particular no asymptotic formula at a
second, larger microscopic radius is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal ArmMenger
open scoped Classical Topology

theorem micro_power {d : ℝ} (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ 3 → s ≤ t →
      phaseCost critical 2 z s t ≤ K*((s:ℝ)/t)^(5/4:ℝ) := by
  obtain ⟨C,Cp,micro⟩ := micro_stars
  let L := d/(1/2:ℝ)^(5/4:ℝ)
  have late := ((sharp.dilate (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_lt_nhds (show L < L+1 from lt_add_one _))
  obtain ⟨T,fromT⟩ := eventually_atTop.mp (late.and (eventually_gt_atTop 12))
  let K := max 1 (max (C*(3*(L+1))) ((T:ℝ)^(5/4:ℝ)))
  have K1 : 1 ≤ K := le_max_left _ _
  refine ⟨K,K1,?_⟩
  intro z s t sp small st
  have pos : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have bound : phaseCost critical 2 0 s t*(t:ℝ)^(5/4:ℝ) ≤ K := by
    by_cases large : T ≤ t
    · obtain ⟨pay,hr⟩ := fromT t large
      change Clock.weight (Clock.diskExit ((1/2:ℝ)*t)) * (t:ℝ)^(5/4:ℝ) < L+1 at pay
      rw [show (1/2:ℝ)*t = (t:ℝ)/2 by ring] at pay
      apply le_trans _ ((le_max_left _ _).trans (le_max_right _ _))
      have init := (micro s t sp small hr).trans
        (mul_le_mul_of_nonneg_left (stars_price (by omega)) Cp.le)
      apply (mul_le_mul_of_nonneg_right init (by positivity : 0 ≤ (t:ℝ)^(5/4:ℝ))).trans
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pay.le (by norm_num)) Cp.le
    have low : phaseCost critical 2 0 s t ≤ 1 := measureReal_le_one
    exact ((mul_le_of_le_one_left (by positivity) low).trans
      (Real.rpow_le_rpow pos.le (by exact_mod_cast (not_le.mp large).le) (by norm_num))).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  apply (shift_price 2 z s t).trans
  rw [Real.div_rpow (by positivity) pos.le,←mul_div_assoc,le_div_iff₀ (by positivity)]
  exact bound.trans (le_mul_of_one_le_right (zero_le_one.trans K1)
    (Real.one_le_rpow (by exact_mod_cast sp) (by norm_num)))

theorem critical_prices {d : ℝ} (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (ann : AnnularTests) : CriticalPrices :=
  ⟨micro_power sharp,ann.four.power (by norm_num),ann.six.power (by norm_num)⟩

private theorem annular_of_gap {k : ℕ} {e a C : ℝ} (gap : e < a)
    (power : ∀ s t : ℕ, 1 ≤ s → s ≤ t → phaseCost critical k 0 s t ≤ C*((s:ℝ)/t)^a) :
    AnnularTest k e := by
  have vanish : Tendsto (fun n : ℕ => C * (n:ℝ)^(-(a-e))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using!
      (((tendsto_rpow_neg_atTop (sub_pos.mpr gap)).comp tendsto_natCast_atTop_atTop).const_mul C)
  obtain ⟨L,slack,lp⟩ := ((vanish.eventually
    (eventually_lt_nhds (by positivity : (0:ℝ)<2^(-e)))).and (eventually_ge_atTop 2)).exists
  have pos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨L,lp,?_⟩
  filter_upwards [eventually_ge_atTop 1] with s sp
  have sr : 0 < (s:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (power s (L*s) sp (Nat.le_mul_of_pos_left _ (by omega))).trans
  rw [Nat.cast_mul,show (s:ℝ)/(L*s) = (L:ℝ)⁻¹ by field_simp,Real.inv_rpow pos.le,
    ← Real.rpow_neg pos.le,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pos.le]
  have pay := mul_le_mul_of_nonneg_right slack.le (by positivity : 0 ≤ (L:ℝ)^(-e))
  rwa [mul_assoc,← Real.rpow_add pos,show -(a-e)+ -e = -a by ring] at pay

/-- Only the ratio field of the critical paper interface is needed.
The normalized fixed-radius limit is replaced by the switching proof. -/
theorem annular_tests_of_papers {D : ℝ → Set Site} {B : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D) : AnnularTests := by
  have main (k : ℕ) (kp : 0 < k) (kind : k+2 = 4 ∨ k+2 = 6) (e a : ℝ) (ep : 0 ≤ e)
      (gap : e < a) (lt : a < polyExponent (k+2)) : AnnularTest k e := by
    obtain ⟨S,raw⟩ := papers.ratio _ kind
    obtain ⟨d,dp,H⟩ := uniform_power_of_sequential_log
      (PhysicalArm.weight D critical (k+2)) lt raw
    let c := max 1 (d^a)⁻¹
    have c1 : 1 ≤ c := le_max_left _ _
    have ap := ep.trans gap.le
    obtain ⟨K,_,all⟩ := late_disk_to_all_annuli disks k kp critical
      (S:=max 1 S) (C:=c) ap (by
        intro u v su uv
        have up : 0 < u := zero_lt_one.trans_le ((le_max_left _ _).trans su)
        have vp := up.trans uv
        by_cases sm : u/v ≤ d
        · exact (H u v su uv sm).trans
            (le_mul_of_one_le_left (Real.rpow_nonneg (div_nonneg up.le vp.le) _) c1)
        apply (show PhysicalArm.weight D critical (k+2) u v ≤ 1 from measureReal_le_one).trans
        have dd := Real.rpow_pos_of_pos dp a
        exact (inv_mul_cancel₀ dd.ne').symm.le.trans (mul_le_mul (le_max_right _ _)
          (Real.rpow_le_rpow dp.le (le_of_not_ge sm) ap) dd.le (zero_le_one.trans c1)))
    exact annular_of_gap gap (all 0)
  exact ⟨main 2 (by decide) (Or.inl rfl) _ (19/16) (by norm_num) (by norm_num)
    (by norm_num [polyExponent]),main 4 (by decide) (Or.inr rfl) _ (11/4)
    (by norm_num) (by norm_num) (by norm_num [polyExponent])⟩

#print axioms micro_power
#print axioms critical_prices
#print axioms annular_tests_of_papers
end KiwiLean.R404.Triangular.Switch
