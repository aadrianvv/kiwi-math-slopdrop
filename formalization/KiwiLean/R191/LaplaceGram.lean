import KiwiLean.R191.LaplaceSupport
import KiwiLean.R191.KernelRadial
import KiwiLean.R191.GramTonelli
import KiwiLean.R191.IncidentMoments

/-! R191 (4) for the actual exponential kernel. Tonelli is applied to an
extended nonnegative function; there is no assumption that the kernel
is finite at every pair, or that L² inputs are pointwise measurable. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Real

namespace KiwiLean.R191
open IncidentMoments

/-- The nonnegative factorization only needs almost-everywhere measurable
test functions, as supplied by the L² hypothesis. -/
theorem gram_kernel_tonelli_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {E : X × Y → ℝ≥0∞} (me : Measurable E)
    {f g : X → ℝ≥0∞} (mf : AEMeasurable f μ) (mg : AEMeasurable g μ) :
    (∫⁻ z, f z.1 * gramKernel ν E z * g z.2 ∂μ.prod μ) =
      ∫⁻ y, positiveTransform μ E f y * positiveTransform μ E g y ∂ν := by
  have he {v : X → ℝ≥0∞} (hv : AEMeasurable v μ) (y : Y) :
      positiveTransform μ E (hv.mk v) y = positiveTransform μ E v y := by
    apply lintegral_congr_ae
    filter_upwards [hv.ae_eq_mk] with x hx
    rw [hx]
  refine Eq.trans ?_ ((gram_kernel_tonelli μ ν me mf.measurable_mk mg.measurable_mk).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae mf.ae_eq_mk,
      Measure.quasiMeasurePreserving_snd.ae mg.ae_eq_mk] with z hz hz'
    rw [hz, hz']
  · apply lintegral_congr
    intro y
    rw [he mf, he mg]

variable {d : ℕ} {K : Set (Ambient d)} {f g : Ambient d → ℝ}

def capWeight (K : Set (Ambient d)) (p : Ambient d × Ambient d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (⟪p.1, p.2⟫ - support K p.2))

theorem measurable_capWeight (hK : IsCompact K) : Measurable (capWeight K) :=
  (((continuous_fst.inner continuous_snd).sub
    ((continuous_support hK).comp continuous_snd)).rexp.measurable).ennreal_ofReal

theorem capKernel_eq_gram (K : Set (Ambient d)) (x y : Ambient d) :
    capKernel K x y = gramKernel volume (capWeight K) (x,y) := by
  apply lintegral_congr
  intro ξ
  unfold capWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inner_add_left]
  congr 2
  ring

theorem positiveTransform_capWeight (hK : IsCompact K)
    (lf : MemLp f 2 (volume.restrict K)) (nf : ∀ x, 0 ≤ f x) (ξ : Ambient d) :
    positiveTransform (volume.restrict K) (capWeight K) (fun x => ENNReal.ofReal (f x)) ξ =
      ENNReal.ofReal (capLaplace K f ξ) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hi : IntegrableOn (fun x => Real.exp (⟪x, ξ⟫ - support K ξ) * f x) K :=
    IntegrableOn.continuousOn_mul (by fun_prop) (lf.integrable (by norm_num)) hK
  unfold capLaplace
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (nf x))]
  apply lintegral_congr
  intro x
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  rfl

theorem capLaplace_product_le (hd : 0 < d) (hK : IsCompact K)
    (lf : MemLp f 2 (volume.restrict K)) (lg : MemLp g 2 (volume.restrict K))
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) :
    (∫ ξ, capLaplace K f ξ * capLaplace K g ξ) ≤
      (2 * π) ^ d * squareNorm (volume.restrict K) f * squareNorm (volume.restrict K) g := by
  obtain ⟨mf, bf⟩ := capLaplace_sq hd hK lf
  obtain ⟨mg, bg⟩ := capLaplace_sq hd hK lg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := volume) (f := capLaplace K f) (g := capLaplace K g)
    (Eventually.of_forall (capLaplace_nonneg nf)) (Eventually.of_forall (capLaplace_nonneg ng))
    (by simpa using mf) (by simpa using mg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine h.trans ((mul_le_mul (Real.sqrt_le_sqrt bf) (Real.sqrt_le_sqrt bg)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  have hp : 0 ≤ (2 * π) ^ d := by positivity
  unfold squareNorm
  rw [Real.sqrt_mul hp, Real.sqrt_mul hp, mul_mul_mul_comm, Real.mul_self_sqrt hp, mul_assoc]

/-- Equation (4): equality by Tonelli and the sharp upper bound by (3). -/
theorem capKernel_bilinear (hd : 0 < d) (hK : IsCompact K)
    (lf : MemLp f 2 (volume.restrict K)) (lg : MemLp g 2 (volume.restrict K))
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) :
    (∫⁻ z, ENNReal.ofReal (f z.1) * capKernel K z.1 z.2 * ENNReal.ofReal (g z.2)
      ∂(volume.restrict K).prod (volume.restrict K)) =
        ENNReal.ofReal (∫ ξ, capLaplace K f ξ * capLaplace K g ξ) ∧
    (∫ ξ, capLaplace K f ξ * capLaplace K g ξ) ≤
      (2 * π) ^ d * squareNorm (volume.restrict K) f * squareNorm (volume.restrict K) g := by
  refine ⟨?_, capLaplace_product_le hd hK lf lg nf ng⟩
  have hi : Integrable (fun ξ => capLaplace K f ξ * capLaplace K g ξ) :=
    (capLaplace_sq hd hK lf).1.integrable_mul (capLaplace_sq hd hK lg).1
  simp_rw [capKernel_eq_gram]
  rw [gram_kernel_tonelli_ae (volume.restrict K) volume (measurable_capWeight hK)
    lf.aemeasurable.ennreal_ofReal lg.aemeasurable.ennreal_ofReal,
    ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun ξ => mul_nonneg (capLaplace_nonneg nf ξ) (capLaplace_nonneg ng ξ))]
  apply lintegral_congr
  intro ξ
  rw [positiveTransform_capWeight hK lf nf, positiveTransform_capWeight hK lg ng,
    ENNReal.ofReal_mul (capLaplace_nonneg nf ξ)]

#print axioms capKernel_bilinear

end KiwiLean.R191
