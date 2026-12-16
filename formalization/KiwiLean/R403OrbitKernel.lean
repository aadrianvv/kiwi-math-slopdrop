import KiwiLean.R403OrbitSignal

/-!
# R403: averaging the physical kernel on orbit restrictions

A bounded jointly measurable covariant kernel need not be integrable on
the entire physical plane. Multiplication by the L¹ window makes the
triple integral absolutely integrable. This permits moving the orbit
average inside, where invariance gives a coefficient of the translation
action at the difference of the two physical variables.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace Classical Real ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace X] {μ : Measure X}

/-- A bounded jointly measurable scalar kernel in relative coordinates. -/
structure Kernel (E X : Type*) [MeasurableSpace X] [MeasurableSpace E] where
  k : X → E → ℂ
  measurable : Measurable (Function.uncurry k)
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ ω y, ‖k ω y‖ ≤ C

namespace Action

variable (a : Action E μ) (k : Kernel E X)

/-- The physical kernel need only be known on L¹ ∩ L². -/
def Realizes (Q : X → Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2) : Prop :=
  ∀ᵐ ω ∂μ, ∀ (g : Lp (α := E) ℂ 2) (u : E → ℂ), Integrable u → ⇑g =ᵐ[volume] u →
    ‖Q ω g‖ ^ 2 = RCLike.re (∫ z : E × E,
      conj (u z.1) * k.k (a.τ (scale z.1) ω) (scale (z.2 - z.1)) * u z.2)

def coefficient (x : Lp ℂ 2 μ) (y : E) : ℂ :=
  ∫ ω, conj (x ω) * k.k ω y * x (a.τ y ω) ∂μ

def paired (c : E → ℝ) (t : E) (x : Lp ℂ 2 μ) (z : E × E) (ω : X) : ℂ :=
  conj (a.signal c t x ω z.1) * k.k (a.τ (scale z.1) ω) (scale (z.2 - z.1)) *
    a.signal c t x ω z.2

def reduced (c : E → ℝ) (t : E) (b : E → ℂ) (z : E × E) : ℂ :=
  ↑(c z.1) * ↑(c z.2) * wave t (scale (z.2 - z.1)) * b (scale (z.2 - z.1))

variable {c : E → ℝ} (t : E) (x : Lp ℂ 2 μ)

lemma paired_measurable (hc : Measurable c) :
    Measurable (Function.uncurry (a.paired k c t x)) := by
  have hs : Measurable (scale (E := E)) := by unfold scale; fun_prop
  have h := a.measurable_signal t x hc
  have h₁ := h.comp (show Measurable (fun z : (E × E) × X ↦ (z.1.1,z.2)) by fun_prop)
  have h₂ := h.comp (show Measurable (fun z : (E × E) × X ↦ (z.1.2,z.2)) by fun_prop)
  have hm : Measurable (fun z : (E × E) × X ↦
      k.k (a.τ (scale z.1.1) z.2) (scale (z.1.2 - z.1.1))) := by
    refine k.measurable.comp ((a.measurable.comp
      ((hs.comp measurable_fst.fst).prodMk measurable_snd)).prodMk ?_)
    exact hs.comp ((continuous_snd.sub continuous_fst).measurable.comp measurable_fst)
  exact ((Complex.continuous_conj.measurable.comp h₁).mul hm).mul h₂

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma average_paired (c : E → ℝ) (z : E × E) :
    (∫ ω, a.paired k c t x z ω ∂μ) = reduced c t (a.coefficient k x) z := by
  unfold reduced coefficient
  conv_rhs => rw [← (a.preserving (scale z.1)).integral_comp', ← integral_const_mul]
  have hτ (ω) : a.τ (scale (z.2 - z.1)) (a.τ (scale z.1) ω) = a.τ (scale z.2) ω := by
    rw [← a.add, scale_sub, sub_add_cancel]
  have hw : wave t (scale (z.2 - z.1)) =
      wave t (scale z.2) * conj (wave t (scale z.1)) := by
    rw [scale_sub, sub_eq_add_neg, StationaryFormula.wave_add_right, StationaryFormula.wave_neg]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω ↦ ?_
  simp only [paired, signal, hτ, hw, map_mul, Complex.conj_ofReal]
  ring

variable [IsFiniteMeasure μ]

lemma paired_integrable (hc : Measurable c) (hi : Integrable c) :
    Integrable (Function.uncurry (a.paired k c t x)) (volume.prod μ) := by
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  have hg := (hi.norm.mul_prod hi.norm).mul_const k.C
  have h (y : E × E → E) (hy : Measurable y) :=
    a.lifted hg hu ((Lp.stronglyMeasurable x).measurable.norm.pow_const _) hy
  have hs : Measurable (scale (E := E)) := by unfold scale; fun_prop
  refine ((h _ (hs.comp measurable_fst)).add (h _ (hs.comp measurable_snd))).mono'
    (a.paired_measurable k t x hc).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ⟨⟨v,w⟩,ω⟩ ↦ ?_
  let V := ‖x (a.τ (scale v) ω)‖
  let W := ‖x (a.τ (scale w) ω)‖
  change ‖a.paired k c t x (v,w) ω‖ ≤ ‖c v‖ * ‖c w‖ * k.C * V ^ 2 +
    ‖c v‖ * ‖c w‖ * k.C * W ^ 2
  simp only [paired, norm_mul, Complex.norm_conj, signal_norm]
  calc
    _ ≤ (‖c v‖ * V * k.C) * (‖c w‖ * W) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (k.bound _ _) (by positivity)) (by positivity)
    _ = ‖c v‖ * ‖c w‖ * k.C * (V * W) := by ring
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (V - W), sq_nonneg V, sq_nonneg W])
        (mul_nonneg (by positivity) k.nonneg)

theorem compression {Q : X → Lp (α := E) ℂ 2 →L[ℂ] Lp (α := E) ℂ 2}
    (hq : a.Realizes k Q) (hc : Measurable c) (hi : Integrable c)
    (hs : Integrable (fun v ↦ c v ^ 2)) :
    Integrable (fun ω ↦ ‖Q ω (a.vector c t x ω)‖ ^ 2) μ ∧
    Integrable (reduced c t (a.coefficient k x)) volume ∧
    (∫ ω, ‖Q ω (a.vector c t x ω)‖ ^ 2 ∂μ) =
      RCLike.re (∫ z : E × E, reduced c t (a.coefficient k x) z) := by
  have h := a.paired_integrable k t x hc hi
  have he : (fun ω ↦ ‖Q ω (a.vector c t x ω)‖ ^ 2) =ᵐ[μ]
      fun ω ↦ RCLike.re (∫ z : E × E, a.paired k c t x z ω) := by
    filter_upwards [hq, a.vector_ae t x hc hi hs] with ω hr hv
    exact hr _ _ hv.1 hv.2
  have h' : (fun z ↦ ∫ ω, a.paired k c t x z ω ∂μ) =
      reduced c t (a.coefficient k x) := funext (a.average_paired k t x c)
  refine ⟨h.integral_prod_right.re.congr he.symm, ?_, ?_⟩
  · rw [← h']
    exact h.integral_prod_left
  · have hi : Integrable (fun ω ↦ ∫ z : E × E, a.paired k c t x z ω) μ :=
      h.integral_prod_right
    rw [integral_congr_ae he, integral_re hi, ← h']
    exact congrArg RCLike.re (integral_integral_swap h).symm

#print axioms average_paired
#print axioms paired_integrable
#print axioms compression

end Action
end KiwiLean.R403.Transfer
