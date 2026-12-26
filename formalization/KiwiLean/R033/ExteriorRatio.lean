import KiwiLean.R033.ExteriorSoftLimit
import KiwiLean.R033.ContinuousTwoZones

/-! A continuous perturbation with a one-sided exponential envelope
has a limiting ratio to the zero wall. The upper bound on this ratio
depends exponentially on the size of the perturbation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem exterior_price_rep (F : FBM.{0} (1/2)) {l : ℝ} {K : ℕ}
    (wide : l ≤ reverseClock 0 1) (cover : reverseClock 0 K ≤ l) :
    ∃ Q : PathLaw (windowKernel (exp l) (exp 0)), ∀ (g : ℝ → ℝ), Continuous g →
      exteriorPrice F l K g = Q.μ.real (below Q.X (Icc l 0) g) := by
  obtain ⟨Q,T,p,read⟩ := reverseWindow_law F wide cover
  refine ⟨Q,?_⟩
  intro g cg
  have ne := nonempty_Icc.mpr (reverseWindow_lt wide).le
  have e : reverseWindowEvent F l 0 K g = T ⁻¹' below Q.X (Icc l 0) g := by
    ext w
    simp only [reverseWindowEvent,historyTest,mem_preimage,mem_ofPred_eq,below,read]
  rw [exteriorPrice,e,below,measureReal_def,
    p.measure_preimage (light_window_below_meas Q _ ne cg).nullMeasurableSet]
  rfl

theorem exterior_ratio_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : FBM.{0} (1/2)) {l : ℝ} {K : ℕ},
      l ≤ reverseClock 0 1 → reverseClock 0 K ≤ l →
      ∀ {D : ℝ}, 0 ≤ D → ∀ g : ℝ → ℝ, Continuous g →
      (∀ t, t ≤ 0 → g t ≤ exteriorCap D t) →
      exteriorPrice F l K g ≤ exp (C*D)*exteriorPrice F l K 0 := by
  obtain ⟨L,lp,pay⟩ := continuous_two_zone_price
  let r := exp (-(1/2:ℝ))
  have rp : 0 < r := exp_pos _
  have ru : r < 1 := exp_lt_one_iff.mpr (by norm_num)
  let a := fun j : ℕ => r^j
  have sa : Summable a := summable_geometric_of_lt_one rp.le ru
  have an (j : ℕ) : 0 ≤ a j := pow_nonneg rp.le _
  refine ⟨L*(∑' j, a j),mul_nonneg lp (tsum_nonneg an),?_⟩
  intro F l K wide cover D dp g cg band
  obtain ⟨Q,rep⟩ := exterior_price_rep F wide cover
  have ne := nonempty_Icc.mpr (reverseWindow_lt wide).le
  let e := fun j => D*a j
  have en (j) : 0 ≤ e j := mul_nonneg dp (an j)
  have high (t : ℝ) (ht : t ∈ Icc l 0) :
      g t ≤ (0:ℝ) + e (distanceZone t 0) + e (distanceZone t 0) := by
    have H := zone_wall_upper (by norm_num : (0:ℝ) ≤ 1/2) 0 t
    rw [sub_zero,abs_of_nonpos ht.2,show -(1/2:ℝ)* -t=t/2 by ring] at H
    rw [zero_add]
    exact (band t ht.2).trans ((mul_le_mul_of_nonneg_left H dp).trans
      (le_add_of_nonneg_right (en _)))
  rw [rep g cg,rep 0 continuous_const]
  have z := pay (exp_pos _) (reverseWindow_band wide) Q _ ne g 0 cg continuous_const
    0 0 e en (sa.mul_left D) (fun _ ht => ⟨exp_le_exp.mpr ht.1,exp_le_exp.mpr ht.2⟩)
    (fun _ _ => le_rfl) high
  have eq : L * ∑' j, e j = L * (∑' j, a j) * D := by
    unfold e
    rw [tsum_mul_left]
    ring
  rwa [eq] at z

theorem exterior_ratio_limit (F : FBM.{0} (1/2)) {l : ℕ → ℝ} {K : ℕ → ℕ}
    (wide : ∀ n, l n ≤ reverseClock 0 1) (cover : ∀ n, reverseClock 0 (K n) ≤ l n)
    (grow : Tendsto l atTop atBot) {D : ℝ} (dp : 0 ≤ D) {g : ℝ → ℝ} (cg : Continuous g)
    (band : ∀ t, t ≤ 0 → |g t| ≤ exteriorCap D t) :
    ∃ c : ℝ, Tendsto (fun n => exteriorPrice F (l n) (K n) g /
      exteriorPrice F (l n) (K n) 0) atTop (𝓝 c) := by
  obtain ⟨C,_,pay⟩ := exterior_ratio_upper
  obtain ⟨c,lim⟩ := exterior_soft_limit F wide cover grow dp cg band
  obtain ⟨b,lim0⟩ := exterior_soft_limit F wide cover grow dp (g:=0) continuous_const
    (fun t _ => by simpa using exteriorCap_nonneg dp t)
  have pos (n) : 0 < exteriorPrice F (l n) (K n) (exteriorCap D) :=
    reverseWindow_mass F (wide n) (cover n) (exteriorCap_cont D)
      (fun t _ => exteriorCap_nonneg dp t)
  have bp : 0 < b := by
    apply (inv_pos.mpr (exp_pos (C*D))).trans_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim0
    refine Eventually.of_forall fun n => (le_div_iff₀ (pos n)).mpr
      ((inv_mul_le_iff₀ (exp_pos _)).mpr ?_)
    exact pay F (wide n) (cover n) dp _ (exteriorCap_cont _) (fun _ _ => le_rfl)
  refine ⟨_,(lim.div lim0 bp.ne').congr ?_⟩
  intro n
  exact div_div_div_cancel_right₀ (pos n).ne' _ _

#print axioms exterior_ratio_upper
#print axioms exterior_ratio_limit
end KiwiLean.R033
