import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! # An oscillatory integral against a decreasing density

Compare all initial chords of the unit circle to the primitive of a
nonnegative truncated cosine. The second mean value theorem transfers
this comparison through a decreasing density, without a layer-cake
interchange. This is the numerical part of Karlin (19). -/
noncomputable section
namespace KiwiLean.R411.Oscillation

open MeasureTheory Set Real intervalIntegral

def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * x)
def chord (x : ℝ) : ℝ := if x ≤ π then cos (x/2) else 0

theorem wave_cont : Continuous wave := by unfold wave; fun_prop

theorem chord_cont : Continuous chord := by
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro x hx
  change x = π at hx
  rw [hx, Real.cos_pi_div_two]

theorem chord_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ chord x := by
  unfold chord
  split_ifs with h
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],by linarith⟩
  · exact le_rfl

theorem chord_integral {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π) :
    (∫ x in (0:ℝ)..b, chord x) = 2 * sin (b/2) := by
  have der (x : ℝ) : HasDerivAt (fun y : ℝ => 2 * sin (y/2)) (cos (x/2)) x := by
    convert (((hasDerivAt_id' x).div_const 2).sin.const_mul (2:ℝ)) using 1
    ring
  have e := integral_eq_sub_of_hasDerivAt (a := 0) (b := b) (fun x _ => der x)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [zero_div,sin_zero,mul_zero,sub_zero] at e
  refine Eq.trans (integral_congr ?_) e
  intro x hx
  rw [uIcc_of_le hb] at hx
  exact ite_eq_left (hx.2.trans hb')

theorem chord_majorizes {b : ℝ} (hb : 0 ≤ b) :
    ‖∫ x in (0:ℝ)..b, wave x‖ ≤ ∫ x in (0:ℝ)..b, chord x := by
  unfold wave
  rw [integral_exp_mul_complex Complex.I_ne_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, norm_div, Complex.norm_I, div_one, Complex.norm_exp_I_mul_ofReal_sub_one]
  by_cases h : b ≤ π
  · rw [chord_integral hb h, Real.norm_of_nonneg (by
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith) (by linarith [Real.pi_pos])))]
  · have L := integral_mono_interval (μ := volume) (f := chord) (a := 0) (b := π) (c := 0) (d := b)
      le_rfl Real.pi_pos.le (le_of_not_ge h)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using chord_nonneg hx.1.le)
      (chord_cont.intervalIntegrable _ _)
    rw [chord_integral Real.pi_pos.le le_rfl,Real.sin_pi_div_two,mul_one] at L
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2) (Real.abs_sin_le_one _)).trans L


theorem decreasing_chord {d : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hmon : AntitoneOn d (Icc 0 b)) (hd : 0 ≤ d b) :
    ‖∫ x in (0:ℝ)..b, d x • wave x‖ ≤ ∫ x in (0:ℝ)..b, d x * chord x := by
  obtain ⟨L, hL, hv⟩ := exists_dual_vector'' ℝ (∫ x in (0:ℝ)..b, d x • wave x)
  have hc : Continuous (fun x => L (wave x)) := L.continuous.comp wave_cont
  have hi : IntervalIntegrable d volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (hmon.integrableOn_isCompact isCompact_Icc)
  have hw : IntervalIntegrable (fun x => d x • wave x) volume 0 b :=
    intervalIntegrable_iff.2 <| (wave_cont.intervalIntegrable 0 b).def'.smul_of_top_right <|
      (hmon.memLp_isCompact isCompact_Icc).mono_measure <|
        Measure.restrict_mono_set volume (uIcc_of_le hb ▸ uIoc_subset_uIcc)
  have hl := hi.mul_continuousOn hc.continuousOn
  have hr := hi.mul_continuousOn chord_cont.continuousOn
  obtain ⟨t,ht,E⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hb hd hmon
    ((hc.sub chord_cont).intervalIntegrable 0 b)
  have comp : L (∫ x in (0:ℝ)..t, wave x) ≤ ∫ x in (0:ℝ)..t, chord x := by
    refine le_trans (le_abs_self _) (le_trans ?_ (chord_majorizes ht.1))
    simpa using L.le_of_opNorm_le hL (∫ x in (0:ℝ)..t, wave x)
  rw [← L.intervalIntegral_comp_comm (wave_cont.intervalIntegrable _ _)] at comp
  simp only [Pi.sub_apply,mul_sub] at E
  rw [integral_sub hl hr, integral_sub (hc.intervalIntegrable _ _) (chord_cont.intervalIntegrable _ _)] at E
  have h0 := hd.trans (hmon (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb)
  change L _ = ‖∫ x in (0:ℝ)..b, d x • wave x‖ at hv
  rw [← hv, ← L.intervalIntegral_comp_comm hw]
  simp only [map_smul, smul_eq_mul]
  exact sub_nonpos.mp (E.trans_le (mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.mpr comp)))


private def poly (x : ℝ) := 1 - x^2/8 + x^4/384

private theorem cos_le_poly {x : ℝ} (hx : 0 ≤ x) : cos (x/2) ≤ poly x := by
  let f (u : ℝ) := poly u - cos (u/2)
  have D (u : ℝ) : HasDerivAt f (-u/4+u^3/96 + sin (u/2)/2) u := by
    unfold f poly
    convert (((hasDerivAt_const u (1:ℝ)).sub (((hasDerivAt_id' u).pow 2).div_const 8)).add
      (((hasDerivAt_id' u).pow 4).div_const 384)).sub ((hasDerivAt_id' u).div_const 2).cos using 1
    ring
  have H : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun u _ => (D u).continuousAt.continuousWithinAt)
      (fun u _ => (D u).differentiableAt.differentiableWithinAt)
    intro u hu
    have hu' : 0 ≤ u := interior_subset hu
    rw [(D u).deriv]
    linarith only [Real.sin_ge_sub_cube (show 0 ≤ u/2 by linarith)]
  have := H (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa [f, poly] using this

private def cost (x : ℝ) := √x * (2 - x^2/20 + x^4/1728)

private theorem cost_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt cost (poly x / √x) x := by
  unfold cost poly
  convert (Real.hasDerivAt_sqrt hx.ne').mul
    (((hasDerivAt_const x (2:ℝ)).sub (((hasDerivAt_id' x).pow 2).div_const 20)).add
      (((hasDerivAt_id' x).pow 4).div_const 1728)) using 1
  have h := Real.sqrt_pos.mpr hx
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply]
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

private theorem cost_le {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ π) : cost x ≤ 2.78 := by
  have H : MonotoneOn cost (Icc 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold cost; fun_prop)
    · intro u hu
      rw [interior_Icc] at hu
      exact (cost_deriv hu.1).differentiableAt.differentiableWithinAt
    intro u hu
    rw [interior_Icc] at hu
    rw [(cost_deriv hu.1).deriv]
    apply div_nonneg _ (Real.sqrt_nonneg _)
    have h := chord_nonneg hu.1.le
    rw [chord,ite_eq_left hu.2.le] at h
    exact h.trans (cos_le_poly hu.1.le)
  refine (H ⟨hx,hπ⟩ ⟨Real.pi_pos.le,le_rfl⟩ hπ).trans ?_
  have h : √π ≤ 1.773 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith [Real.pi_lt_d4]
  have h₂ := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2
  have h₄ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le 4
  have L : 2 - π^2/20 + π^4/1728 ≤ 1.563 := by linarith only [h₂,h₄]
  exact (mul_le_mul_of_nonneg_left L (Real.sqrt_nonneg _)).trans (by linarith only [h])


/-- The normalized estimate in (19) after pushing forward along the phase.
The value of the density at zero can be any finite upper bound. -/
theorem density_bound {d : ℝ → ℝ} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmon : AntitoneOn d (Icc 0 b)) (hd : 0 ≤ d b)
    (size : ∀ x ∈ Ioo 0 b, d x * √x ≤ c) :
    ‖∫ x in (0:ℝ)..b, d x • wave x‖ ≤ c * 2.78 := by
  let t := min b π
  have ht : 0 ≤ t := le_min hb Real.pi_pos.le
  have tb : t ≤ b := min_le_left _ _
  have tp : t ≤ π := min_le_right _ _
  have ih : IntervalIntegrable d volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr (hmon.integrableOn_isCompact isCompact_Icc)
  have ih' := ih.mul_continuousOn chord_cont.continuousOn
  have vanish : (∫ x in t..b, d x * chord x) = 0 := by
    rw [integral_of_le tb]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have H : π < x := by
      exact (min_lt_iff.mp hx.1).resolve_left (not_lt.mpr hx.2)
    simp [chord,not_le.mpr H]
  have I := (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp ih'
  have I₁ := I.mono_set (Icc_subset_Icc le_rfl tb)
  have I₂ := I.mono_set (Icc_subset_Icc ht le_rfl)
  have add := integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr I₁)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le tb).mpr I₂)
  rw [vanish,add_zero] at add
  refine (decreasing_chord hb hmon hd).trans (add.symm.le.trans ?_)
  have upper := integral_le_sub_of_hasDeriv_right_of_le (g := fun x => c * cost x)
    ht (by unfold cost; fun_prop)
    (fun x hx => ((cost_deriv hx.1).const_mul c).hasDerivWithinAt) I₁
  refine (upper ?_).trans ?_
  · intro x hx
    have xb := hx.2.trans_le tb
    have xp := hx.2.trans_le tp
    have L := chord_nonneg hx.1.le
    rw [chord,ite_eq_left xp.le] at L ⊢
    rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr hx.1),mul_right_comm]
    exact mul_le_mul (size x ⟨hx.1,xb⟩) (cos_le_poly hx.1.le) L hc
  · rw [show cost 0 = 0 by simp [cost],mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (cost_le ht tp) hc

#print axioms density_bound
end KiwiLean.R411.Oscillation
