import KiwiLean.R404.SixToFive
import KiwiLean.R404.TriangularArmFromEnvelope

/-! The absolute one-arm envelope turns a five-arm area estimate on
arbitrarily large aspect ratios into a quantitative six-arm test. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger Switch
open scoped Topology Classical

theorem spare_power {M D : ℝ} (env : CriticalEnvelope M D) {s t : ℕ}
    (sp : 1 ≤ s) (st : s < t) :
    (siteLaw critical).real (anywhere 0 s t) ≤
      completeCoeff M D 1 * (2:ℝ)^armExponent * ((s:ℝ)/t)^armExponent := by
  have half : halfArm critical t M := fun u up _ => (env.prior u up).trans (by linarith)
  have pay := env.annular (p:=critical) (K:=1) le_rfl le_rfl half
    (by omega : 2 ≤ s+1) st (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  have inc : anywhere 0 s t ⊆ {ω | OpenAnnulus ω 0 (s+1) t} := by
    rintro ω ⟨a,ha,b,hb,w⟩
    obtain ⟨v,hv,path⟩ := after_last_inner (x:=0) (s:=s+1) (by omega) w ha
      (show ¬latticeDist 0 b ≤ s by omega)
    exact ⟨v,b,hv,hb,by rwa [← inter_assoc]⟩
  apply ((measureReal_mono inc).trans pay).trans
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast (show s+1 ≤ 2*s by omega))
      (by positivity)) (by norm_num [armExponent]))
    (zero_le_one.trans (completeCoeff_ge ..))

theorem six_power_test {M D : ℝ} (env : CriticalEnvelope M D) (five : FiveArea) :
    AnnularTest 4 (33/16) := by
  obtain ⟨C,cp,law⟩ := five
  let A := completeCoeff M D 1 * (2:ℝ)^armExponent
  let e : ℝ := 33/16
  have gap : 0 < 2+armExponent-e := by norm_num [e,armExponent]
  have vanish : Tendsto (fun n : ℕ => C*A*(n:ℝ)^(-(2+armExponent-e))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using!
      (((tendsto_rpow_neg_atTop gap).comp tendsto_natCast_atTop_atTop).const_mul (C*A))
  obtain ⟨N,late⟩ := eventually_atTop.mp (vanish.eventually
    (eventually_lt_nhds (by positivity : (0:ℝ)<2^(-e))))
  obtain ⟨L,lp,trial⟩ := law (N+2)
  have pos : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨L,by omega,?_⟩
  filter_upwards [trial,eventually_ge_atTop 1] with s h sp
  have st : s < L*s := by
    have := Nat.mul_le_mul_right s (by omega : 2 ≤ L)
    omega
  have sr : 0 < (s:ℝ) := Nat.cast_pos.mpr sp
  have spare := spare_power env sp st
  rw [Nat.cast_mul,show (s:ℝ)/(L*s) = (L:ℝ)⁻¹ by field_simp,Real.inv_rpow pos.le,
    ← Real.rpow_neg pos.le] at spare
  apply ((spare_cost critical 3 0 s (L*s)).trans
    (mul_le_mul h spare measureReal_nonneg (by positivity))).trans
  have pay := mul_le_mul_of_nonneg_right (late L (by omega)).le (by positivity : 0 ≤ (L:ℝ)^(-e))
  rw [mul_assoc (C*A),← Real.rpow_add pos,show -(2+armExponent-e)+ -e = -(2+armExponent) by ring,
    Real.rpow_neg pos.le,Real.rpow_add pos,Real.rpow_two,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) pos.le] at pay
  apply le_trans _ pay
  rw [Real.rpow_neg pos.le]
  unfold A
  exact le_of_eq (by ring)

#print axioms six_power_test
end KiwiLean.R404.Triangular.Shore
