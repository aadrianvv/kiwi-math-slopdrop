import KiwiLean.R007.OrdinarySumThreshold
import KiwiLean.R007.OrdinaryMarkedPrice

/-! The area sum is tight relative to the retained survival price. Its
main scalar lies on a sheet independent of the retained comparisons. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal Topology MeasureTheory ProbabilityTheory RealInnerProductSpace

theorem sum_full_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P)
    {m : ℕ} {M X ε : ℝ} (xp : 0 < X) (bd : ‖sumFull m M‖^2 ≤ X^2 * ε) :
    P.real {z | sqrt 2 * X < |sqrt 2 * (sumRead J m M z / sqrt M)|} ≤ ε := by
  let v := sumFull m M
  have H := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ fun z => sq_nonneg (J v z))
    (Lp.memLp (J v)).integrable_sq (X^2)
  have norm : (∫ z, (J v z)^2 ∂P) = ‖v‖^2 := by
    rw [← J.norm_map,← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  rw [norm] at H
  have tail := (mul_le_mul_iff_right₀ (sq_pos_of_pos xp)).mp (H.trans bd)
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans tail
  filter_upwards [sum_full_read J m M] with z eq
  intro bad
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at bad
  rw [← sq_abs (J v z),eq]
  exact pow_le_pow_left₀ xp.le (le_of_lt ((mul_lt_mul_iff_right₀
    (by positivity : 0 < sqrt 2)).mp bad)) _

theorem retained_sum_tight {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] Lp ℝ 2 P}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {m : ℕ → ℕ} {M : ℕ → ℝ} {θ : ℝ}
    (ml : Tendsto m atTop atTop) (mp : ∀ n, 0 < M n)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ)) (tp : 0 < θ)
    {D η ε : ℝ} (dp : 0 ≤ D) (_hp : 0 ≤ η) (ep : 0 < ε) :
    ∃ X : ℝ, 0 < X ∧ ∀ᶠ n in atTop, ∀ (hm : 0 < m n) (lim : (m n : ℝ) ≤ M n),
      let T := log ((m n:ℝ)+1)
      let Q := (((P.restrict (ordinarySoftWall J T D η)).prod P).prod P).prod (permanentUniforms (m n))
      Q.real {z | X < |wingTotal (M n) (mp n) (permanentGibbsPair J hm (mp n) lim z).swap|} ≤
        softMass P J T D η * ε := by
  let C := 3 + sqrt (clock θ)
  let Y := sqrt (C^2 / (ε/2))
  have yp : 0 < Y := by unfold Y C; positivity
  refine ⟨1 + sqrt 2 * Y, by positivity,?_⟩
  have large := tendsto_atTop_mono' atTop cap (tendsto_natCast_atTop_atTop.comp ml)
  have low := sumStart_small mp large cap
  have top := sum_tail_limit mp large cap heat tp
  have raw := permanent_sum_replacement J law zero_lt_one (half_pos ep)
  filter_upwards [ml.eventually raw,(ordinary_side_log_tendsto ml).eventually_ge_atTop 1,
    low.eventually_lt_const zero_lt_one,
    top.eventually_lt_const (lt_add_one (sqrt (clock θ)))] with n raw time low top
  intro hm lim T Q
  let A := ordinarySoftWall J T D η
  let U := fun z => wingTotal (M n) (mp n) (permanentGibbsPair J hm (mp n) lim z).swap
  let V := fun z => sqrt 2 * (sumRead J (m n) (M n) z / sqrt (M n))
  have near : Q.real {z | 1 < |U z - V z.1.2|} ≤ P.real A * (ε/2) :=
    raw hm (mp n) lim (grid T) (fun q => softProfile T D η (grid T q)) time le_rfl
      (grid_mem (zero_le_one.trans time)) (fun _ => mul_nonneg dp (exp_pos _).le)
  have bd : ‖sumFull (m n) (M n)‖ ≤ C := by
    have H := norm_sub_norm_le (sumFull (m n) (M n)) (sumTail (m n) (M n))
    have L := sqrt_le_sqrt low.le
    rw [sqrt_one] at L
    unfold C
    linarith only [H,L,top,sum_start_cost hm (mp n) lim]
  have sq : ‖sumFull (m n) (M n)‖^2 ≤ Y^2 * (ε/2) := by
    rw [show Y^2 = C^2 / (ε/2) from sq_sqrt (by positivity),
      div_mul_cancel₀ _ (half_pos ep).ne']
    exact pow_le_pow_left₀ (norm_nonneg _) bd _
  have tail : Q.real {z | sqrt 2 * Y < |V z.1.2|} ≤ P.real A * (ε/2) :=
    (third_sheet_price P A (m n) {z | sqrt 2 * Y < |V z|}).trans_le
      (mul_le_mul_of_nonneg_left (sum_full_tail J yp sq) measureReal_nonneg)
  refine (measureReal_mono ?_ (measure_ne_top Q _)).trans
    ((measureReal_union_le ..).trans ((add_le_add near tail).trans_eq ?_))
  · intro z bad
    by_cases h : 1 < |U z - V z.1.2|
    · exact Or.inl h
    · refine Or.inr ?_
      change 1 + sqrt 2 * Y < |U z| at bad
      change sqrt 2 * Y < |V z.1.2|
      have H := abs_add_le (U z - V z.1.2) (V z.1.2)
      rw [sub_add_cancel] at H
      linarith only [H,bad,not_lt.mp h]
  · rw [← mul_add, add_halves]
    rfl

#print axioms retained_sum_tight
end KiwiLean.R007.Gaussian
