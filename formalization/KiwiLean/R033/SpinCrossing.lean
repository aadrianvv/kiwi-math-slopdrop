import KiwiLean.R033.SechScalarSplit

/-! A scalar Gaussian crossing rule for finite products of signs.
We integrate exactly over the crossing interval before taking limits. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def spin (x : ℝ) : ℝ := if x ≤ 0 then -1 else 1

@[fun_prop] theorem measurable_spin : Measurable spin :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

@[simp] theorem abs_spin (x : ℝ) : |spin x| = 1 := by unfold spin; split <;> simp

theorem spin_pos_mul {a : ℝ} (ap : 0 < a) (x : ℝ) : spin (a*x) = spin x := by
  have e : a*x ≤ 0 ↔ x ≤ 0 := by simpa using (mul_le_mul_iff_right₀ ap (b := x) (c := 0))
  simp [spin,e]

theorem spin_neg {x : ℝ} (xn : x ≠ 0) : spin (-x) = -spin x := by
  rcases xn.lt_or_gt with h|h
  · simp [spin,h.le,not_le.mpr h]
  · simp [spin,h.le,not_le.mpr h]

theorem spin_tendsto {α : Type*} {l : Filter α} {x : ℝ} {f : α → ℝ}
    (xn : x ≠ 0) (t : Tendsto f l (𝓝 x)) :
    Tendsto (fun u => spin (f u)) l (𝓝 (spin x)) := by
  apply tendsto_const_nhds.congr'
  rcases xn.lt_or_gt with h|h
  · filter_upwards [t.eventually (gt_mem_nhds h)] with u hu
    simp [spin,h.le,hu.le]
  · filter_upwards [t.eventually (lt_mem_nhds h)] with u hu
    simp [spin,not_le.mpr h,not_le.mpr hu]

theorem spin_crossing_integral (a : ℝ) (H : ℝ → ℝ) :
    (∫ x, (spin (x+a) - spin x) * H x ∂gaussianReal 0 1) =
    2*a * ∫ t in Ioc (0:ℝ) 1, gaussianPDFReal 0 1 (-a*t) * H (-a*t) := by
  let f := fun x => gaussianPDFReal 0 1 x * H x
  have int : (∫ x, (spin (x+a) - spin x) * H x ∂gaussianReal 0 1) =
      2 * ∫ x in -a..0, f x := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    rcases le_total (-a) 0 with h|h
    · rw [intervalIntegral.integral_of_le h,←integral_indicator measurableSet_Ioc,
        ←integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Set.indicator,mem_Ioc,spin,smul_eq_mul,f]
      split_ifs <;> first | ring1 | exfalso; grind
    · rw [intervalIntegral.integral_of_ge h,←integral_indicator measurableSet_Ioc,
        ←neg_mul_eq_mul_neg,←integral_const_mul,←integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Set.indicator,mem_Ioc,spin,smul_eq_mul,f]
      split_ifs <;> first | ring1 | exfalso; grind
  have m := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f (-a)
  rw [smul_eq_mul,mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_symm] at m
  rw [int,←neg_eq_iff_eq_neg.mpr m]
  unfold f
  ring

theorem gaussianPDFReal_std_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero]
  gcongr _ * Real.exp ?_
  nlinarith [sq_nonneg x]

theorem spin_crossing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ → Ω → ℝ} {H : ℝ → Ω × ℝ → ℝ} {b A d : Ω → ℝ}
    (mB : ∀ h, Measurable (B h)) (mH : ∀ h, Measurable (H h)) (Hb : ∀ h z, |H h z| ≤ 1)
    (idom : Integrable d P)
    (bd : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ w, |B h w| ≤ d w)
    (tB : ∀ w, Tendsto (fun h => B h w) (𝓝[≠] 0) (𝓝 (b w)))
    (tH : ∀ᵐ w ∂P, ∀ x : ℝ → ℝ, Tendsto x (𝓝[≠] 0) (𝓝 0) →
      Tendsto (fun h => H h (w,x h)) (𝓝[≠] 0) (𝓝 (A w))) :
    Tendsto (fun h => h⁻¹ * ∫ z, (spin (z.2 + h*B h z.1) - spin z.2) * H h z
      ∂P.prod (gaussianReal 0 1)) (𝓝[≠] (0:ℝ))
      (𝓝 (2 * gaussianPDFReal 0 1 0 * ∫ w, b w * A w ∂P)) := by
  let V := (volume : Measure ℝ).restrict (Ioc 0 1)
  let Q := P.prod V
  let x := fun h (z : Ω × ℝ) => -(h * B h z.1) * z.2
  let g := fun h (z : Ω × ℝ) =>
    2 * B h z.1 * (gaussianPDFReal 0 1 (x h z) * H h (z.1,x h z))
  let G := fun z : Ω × ℝ => 2 * gaussianPDFReal 0 1 0 * (b z.1 * A z.1)
  let D := fun z : Ω × ℝ => 2 * d z.1 * gaussianPDFReal 0 1 0
  have int : Integrable D Q :=
    ((idom.comp_fst V).const_mul (2:ℝ)).mul_const _
  have mg (h : ℝ) : AEStronglyMeasurable (g h) Q := by
    have mx : Measurable (x h) := (((mB h).comp measurable_fst).const_mul _).neg.mul measurable_snd
    exact ((((mB h).comp measurable_fst).const_mul _).mul
      (((measurable_gaussianPDFReal _ _).comp mx).mul
        ((mH h).comp (measurable_fst.prodMk mx)))).aestronglyMeasurable
  have bound : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ᵐ z ∂Q, ‖g h z‖ ≤ D z := by
    filter_upwards [bd] with h hh
    refine ae_of_all _ fun z => ?_
    dsimp only [g,D]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    have nn := gaussianPDFReal_nonneg 0 1 (x h z)
    refine mul_le_mul (by gcongr; exact hh z.1) ?_ (by positivity)
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hh z.1)))
    exact (mul_le_of_le_one_right nn (Hb _ _)).trans (gaussianPDFReal_std_le _)
  have lim : ∀ᵐ z ∂Q, Tendsto (fun h => g h z) (𝓝[≠] 0) (𝓝 (G z)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := V)).ae tH] with z hz
    have tx : Tendsto (fun h => x h z) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_mul,neg_zero,x,id_eq] using
        (((tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) tendsto_id).mul (tB z.1)).neg.mul_const z.2)
    have c : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    have l := ((tB z.1).const_mul (2:ℝ)).mul
      ((c.continuousAt.tendsto.comp tx).mul (hz _ tx))
    convert l using 2
    dsimp [G]
    ring
  have vl : V.real univ = 1 := by
    simp [V,measureReal_restrict_apply,Real.volume_real_Ioc]
  have lt := tendsto_integral_filter_of_dominated_convergence D
    (Eventually.of_forall mg) bound int lim
  have eq : (∫ z, G z ∂Q) = 2 * gaussianPDFReal 0 1 0 * ∫ w, b w * A w ∂P := by
    unfold G Q
    rw [integral_const_mul,integral_fun_fst (fun w => b w * A w),vl,one_smul]
  rw [eq] at lt
  apply lt.congr'
  filter_upwards [bound,self_mem_nhdsWithin] with h bh hn
  have h0 : h ≠ 0 := hn
  have hi : Integrable (fun z : Ω × ℝ => (spin (z.2 + h*B h z.1) - spin z.2) * H h z)
      (P.prod (gaussianReal 0 1)) := by
    refine (integrable_const (2:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Hb _ _)).trans
      ((abs_sub _ _).trans (by simp; norm_num))
  rw [integral_prod _ (int.mono' (mg h) bh),integral_prod _ hi,←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only [g,x,V]
  rw [spin_crossing_integral (h * B h w) (fun u => H h (w,u)),integral_const_mul]
  field_simp

#print axioms spin_crossing
end KiwiLean.R033
