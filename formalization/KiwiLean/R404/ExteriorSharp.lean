import KiwiLean.R404.GateSharp
import KiwiLean.R404.ExteriorPrice
import KiwiLean.R404.SwitchPrices

/-! At the critical parameter, separated exterior arms cost at most
a constant times the radius ratio raised to the power 5/4. Neither a macroscopic annulus
estimate nor a near-critical comparison is needed here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal ArmMenger Pivotal

theorem critical_long_lower (low : CriticalLower) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ h : ℕ in atTop,
      a ≤ (siteLaw critical).real (cross h (34*h) (34*h)) * (h:ℝ)^(5/4:ℝ) := by
  obtain ⟨q,qp,law⟩ := record_critical_strip_windows
  obtain ⟨a,ap,base⟩ := low
  let c := q^(2*32+1) * q^(2*2+1)
  have cp : 0 < c := by unfold c; positivity
  refine ⟨a*(c^2*c^2),by positivity,?_⟩
  filter_upwards [base,eventually_gt_atTop 0] with h small hp
  have eq : unitInterval.symm critical = critical :=
    Subtype.ext (by change 1-(1:ℝ)/2 = 1/2; norm_num)
  have rails := mul_le_mul (pow_le_pow_left₀ cp.le (rail_from_window hp (law h)) 2)
    (pow_le_pow_left₀ cp.le (rail_from_window hp
      (show StripWindow (unitInterval.symm critical) q h by rw [eq]; exact law h)) 2)
      (sq_nonneg _) (sq_nonneg _)
  apply (mul_le_mul small rails (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (ap.le.trans small)).trans
  rw [mul_right_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (grow_cross critical hp) (by positivity)

theorem critical_exterior_pivot (low : CriticalLower) {k : ℕ} (kp : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, ∀ z : Site,
      innerBlock n z (16*t+3*t) →
      c * (siteLaw critical).real (exterior n z (16*t) (t/(4*k))) ≤
        (siteLaw critical).real {ω | pivotalRect n n z ω} * (t:ℝ)^(5/4:ℝ) := by
  obtain ⟨a,ap,lower⟩ := critical_long_lower low
  obtain ⟨q,qp,win⟩ := record_critical_strip_windows
  obtain ⟨c,cp,pay⟩ := exterior_price_given kp ap qp
  obtain ⟨T,fromT⟩ := eventually_atTop.mp lower
  refine ⟨c,cp,?_⟩
  filter_upwards [eventually_ge_atTop ((T+32)*(4096*k))] with t big n z board
  have th : T+32 ≤ t/(4096*k) := (Nat.le_div_iff_mul_le (by omega : 0 < 4096*k)).mpr big
  have eq : unitInterval.symm critical = critical :=
    Subtype.ext (by change 1-(1:ℝ)/2 = 1/2; norm_num)
  exact pay t (by omega) n z board critical (fromT _ (by omega)) (win _) (by rw [eq]; exact win _)

theorem critical_exterior_sharp {d : ℝ} (dp : 0 < d)
    (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d) (k : ℕ) (kp : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ B : ℕ, 20*t ≤ B →
      (siteLaw critical).real (exterior (2*B) (B,B) (16*t) (t/(4*k))) ≤
        C * ((t:ℝ)/B)^(5/4:ℝ) := by
  obtain ⟨c,cp,pay⟩ := critical_exterior_pivot (critical_lower_sharp dp sharp) kp
  obtain ⟨K,K1,power⟩ := Switch.micro_power sharp
  have Kp : 0 < K := zero_lt_one.trans_le K1
  refine ⟨K * (4:ℝ)^(5/4:ℝ) / c,by positivity,?_⟩
  filter_upwards [pay,eventually_ge_atTop 1] with t cost tp B big
  let z : Site := (B,B)
  let r := B-1
  have rp : 2 ≤ r := by unfold r; omega
  have bp : 0 < (B:ℝ) := Nat.cast_pos.mpr (by omega)
  have board : innerBlock (2*B) z (16*t+3*t) := by
    rintro ⟨x,y⟩ h
    simp only [boxAround,mem_ofPred_eq,latticeDist,siteRadius,z,Prod.fst_sub,Prod.snd_sub] at h
    simp only [axisRectangle,mem_prod,mem_Icc,Nat.cast_mul,Nat.cast_ofNat,zero_add]
    omega
  have near : r < nearestDepth (2*B) (2*B) z := by
    simp only [r,nearestDepth,horizontalDepth,verticalDepth,leftDepth,rightDepth,bottomDepth,
      topDepth,z,Nat.cast_mul,Nat.cast_ofNat]
    omega
  have sub : {ω | pivotalRect (2*B) (2*B) z ω} ⊆ phaseEvent 2 z 2 r :=
    fun _ h => point_to_annular_four rp
      (pivotal_four_near (by omega) (by omega) h (by omega) near)
  have pow := (measureReal_mono (μ:=siteLaw critical) sub).trans
    (power z 2 r (by omega) (by omega) rp)
  have rp' : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have ratio : (2:ℝ)/r ≤ 4/B := by
    rw [div_le_div_iff₀ rp' bp]
    exact_mod_cast (show 2*B ≤ 4*r by unfold r; omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ cp,mul_comm _ c]
  apply (cost _ _ board).trans
  apply (mul_le_mul_of_nonneg_right pow (by positivity : 0 ≤ (t:ℝ)^(5/4:ℝ))).trans
  push_cast
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ratio (by norm_num : (0:ℝ) ≤ 5/4)) Kp.le)
    (by positivity : 0 ≤ (t:ℝ)^(5/4:ℝ))).trans
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 4) bp.le,Real.div_rpow (Nat.cast_nonneg _) bp.le]
  exact le_of_eq (by ring)

#print axioms critical_exterior_sharp
end KiwiLean.R404.Triangular.Nolin.Gates
