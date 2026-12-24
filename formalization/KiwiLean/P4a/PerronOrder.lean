import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! The real positive cone of L², its dual pairing, and strict
positivity in the almost-everywhere sense. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}

abbrev V (μ : Measure S) := Lp ℝ 2 μ
abbrev Op (μ : Measure S) := V μ →L[ℝ] V μ

def Positive (T : Op μ) : Prop := ∀ x, 0 ≤ x → 0 ≤ T x
def Improving (T : Op μ) : Prop :=
  ∀ x, 0 ≤ x → x ≠ 0 → ∀ᵐ w ∂μ, 0 < T x w

variable {x y : V μ} {c : ℝ} {T : Op μ}

theorem scale_le (hc : 0 ≤ c) (h : x ≤ y) : c • x ≤ c • y := by
  refine (Lp.coeFn_le _ _).mp ?_
  filter_upwards [(Lp.coeFn_le _ _).mpr h,Lp.coeFn_smul c x,Lp.coeFn_smul c y] with a ha hx hy
  rw [hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ha hc

theorem scale_nonneg (hc : 0 ≤ c) (h : 0 ≤ x) : 0 ≤ c • x := by
  simpa only [smul_zero] using scale_le hc h

theorem abs_scale (hc : 0 ≤ c) (x : V μ) : |c • x| = c • |x| := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_abs (c • x),Lp.coeFn_smul c x,Lp.coeFn_smul c |x|,Lp.coeFn_abs x]
    with a h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h₄,abs_mul,abs_of_nonneg hc]

theorem abs_cont : Continuous (fun x : V μ ↦ |x|) :=
  continuous_id.sup continuous_id.neg

theorem abs_nonzero (hx : x ≠ 0) : |x| ≠ 0 := by
  intro he
  exact hx (norm_eq_zero.mp (by rw [← norm_abs_eq_norm,he,norm_zero]))

theorem norm_mono (hx : 0 ≤ x) (hxy : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  apply norm_le_norm_of_abs_le_abs
  rwa [abs_of_nonneg hx,abs_of_nonneg (hx.trans hxy)]

theorem pair_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ ⟪x,y⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg _).mpr hx,(Lp.coeFn_nonneg _).mpr hy] with a ha hb
  exact mul_nonneg hb ha

theorem pair_pos (hx : ∀ᵐ w ∂μ, 0 < x w) (hy : 0 ≤ y) (hne : y ≠ 0) : 0 < ⟪x,y⟫ := by
  rw [L2.inner_def]
  have h : 0 ≤ᵐ[μ] (fun w ↦ ⟪x w,y w⟫) := by
    filter_upwards [hx,(Lp.coeFn_nonneg _).mpr hy] with w h₁ h₂
    exact mul_nonneg h₂ h₁.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) (fun he ↦ hne ?_)
  have hz := (integral_eq_zero_iff_of_nonneg_ae h (L2.integrable_inner x y)).mp he.symm
  apply Lp.ext
  filter_upwards [hx,hz,Lp.coeFn_zero ℝ 2 μ] with w hp heq hzero
  change y w * x w = 0 at heq
  rw [hzero]
  exact (mul_eq_zero.mp heq).resolve_right hp.ne'

theorem Positive.monotone (hT : Positive T) : Monotone T := by
  intro x y he
  have h := hT _ (sub_nonneg.mpr he)
  rwa [map_sub,sub_nonneg] at h

theorem Positive.abs_le (hT : Positive T) (x : V μ) : |T x| ≤ T |x| := by
  change T x ⊔ -(T x) ≤ T |x|
  refine sup_le (hT.monotone (le_abs_self x)) ?_
  rw [← map_neg]
  exact hT.monotone (neg_le_abs x)

theorem Improving.positive (hT : Improving T) : Positive T := by
  intro x hx
  by_cases he : x = 0
  · rw [he,map_zero]
  exact (Lp.coeFn_nonneg _).mp ((hT x hx he).mono fun _ h ↦ h.le)

theorem Improving.scale (hT : Improving T) (hc : 0 < c) : Improving (c • T) := by
  intro x hx hne
  filter_upwards [hT x hx hne,Lp.coeFn_smul c (T x)] with w hw he
  change 0 < (c • T x) w
  rw [he,Pi.smul_apply,smul_eq_mul]
  exact mul_pos hc hw

#print axioms pair_pos
#print axioms Positive.abs_le
end
end KiwiLean.P4a.Perron
