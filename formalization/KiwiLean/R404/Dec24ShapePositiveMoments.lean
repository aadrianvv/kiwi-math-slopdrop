import KiwiLean.R404.Dec24ShapeExponentialMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space

/-! K1613, §5. Every positive power of a nonnegative observable
bounded by a constant times the support radius has a uniform moment
bound under the exponential radius envelope. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory Asymptotics
open scoped ENNReal Topology

theorem rpow_le_exponential {p b : ℝ} (hp : 0<p) (hb : 0<b) :
    ∃ B>0, ∀ x≥0, x^p≤B*Real.exp (b*x) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((isLittleO_rpow_exp_pos_mul_atTop p hb).bound (show 0<(1:ℝ) by norm_num))
  let T := max R 1
  have t1 : 1≤T := le_max_right _ _
  let B := T^p
  have b1 : 1≤B := by simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) t1 hp.le
  refine ⟨B,zero_lt_one.trans_le b1,?_⟩
  intro x hx
  by_cases h : T≤x
  · have H := hR x ((le_max_left R 1).trans h)
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx _),abs_of_pos (Real.exp_pos _),one_mul] at H
    exact H.trans (le_mul_of_one_le_left (Real.exp_pos _).le b1)
  · have H := Real.rpow_le_rpow hx (le_of_not_ge h) hp.le
    exact H.trans (le_mul_of_one_le_right (zero_lt_one.trans_le b1).le (Real.one_le_exp (mul_nonneg hb.le hx)))

theorem dominated_positive_moment {E : Type*} [MeasurableSpace E]
    {p a c : ℝ} (hp : 0<p) (ha : 0≤a) (hc : 0<c) :
    ∃ B>0, ∀ (μ : Measure E) {X Y : E→ℝ}, Measurable X → Measurable Y →
      (∀ᵐ x ∂μ, 0≤X x ∧ 0≤Y x ∧ Y x≤a*X x) →
      ∀ C≥0, (∀ k : ℕ, μ {x | (k:ℝ)≤X x} ≤ ENNReal.ofReal (C*Real.exp (-c*k))) →
      Integrable (fun x => (Y x)^p) μ ∧
      (∫ x, (Y x)^p ∂μ)≤B*(C*Real.exp (c/2)/(1-Real.exp (-c/2))) := by
  obtain ⟨D,hD,dom⟩ := rpow_le_exponential hp (show 0<c/2 by positivity)
  let B := max 1 (a^p*D)
  have bpos : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,bpos,?_⟩
  intro μ X Y mX mY sup C hC tail
  have expBound := exponential_tail_moment μ mX (sup.mono fun _ hx => hx.1) hC hc tail
  let e (x : E) := Real.exp ((c/2)*X x)
  have ei : Integrable e μ := by
    refine ⟨(by dsimp [e]; fun_prop : Measurable e).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr
    exact expBound.trans_lt ENNReal.ofReal_lt_top
  have point : ∀ᵐ x ∂μ, (Y x)^p≤B*e x := by
    filter_upwards [sup] with x hx
    obtain ⟨hx,hy,hxy⟩ := hx
    calc
      _ ≤ (a*X x)^p := Real.rpow_le_rpow hy hxy hp.le
      _ = a^p*(X x)^p := Real.mul_rpow ha hx
      _ ≤ a^p*(D*e x) := mul_le_mul_of_nonneg_left (dom _ hx) (Real.rpow_nonneg ha _)
      _ ≤ B*e x := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have nonneg : ∀ᵐ x ∂μ, 0≤(Y x)^p := sup.mono fun x hx => Real.rpow_nonneg hx.2.1 _
  have yi : Integrable (fun x => (Y x)^p) μ := (ei.const_mul B).mono'
    (by fun_prop : Measurable (fun x => (Y x)^p)).aestronglyMeasurable
    (by filter_upwards [point,nonneg] with x hx hy; simpa only [Real.norm_eq_abs,abs_of_nonneg hy] using hx)
  have eb : (∫ x, e x ∂μ)≤C*Real.exp (c/2)/(1-Real.exp (-c/2)) := by
    have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top expBound
    have coeff : 0≤C*Real.exp (c/2)/(1-Real.exp (-c/2)) := by
      apply div_nonneg (by positivity)
      linarith [Real.exp_lt_one_iff.mpr (show -c/2<0 by linarith)]
    rw [ENNReal.toReal_ofReal coeff] at H
    exact (by rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => (Real.exp_pos _).le)) ei.aestronglyMeasurable]; exact H)
  exact ⟨yi,(integral_mono_ae yi (ei.const_mul B) point).trans (by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left eb bpos.le)⟩

#print axioms dominated_positive_moment
end KiwiLean.R404.Shape
end
