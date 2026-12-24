import KiwiLean.R007.IidChargeCharacteristic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! An arbitrary independent nonnegative *integer* charge of mean o(s)
may be attached to a whole-block lattice inversion. Moduli can only
improve, and no new minor arc or moment assumptions are needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Real
open scoped ENNReal Topology
open KiwiLean.R404 (latticePhase norm_latticePhase)

def sumChargeLaw (μ κ:Measure ℕ):Measure ℕ:=(μ.prod κ).map (fun q:ℕ×ℕ=>q.1+q.2)
instance (μ κ:Measure ℕ) [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]:
    IsProbabilityMeasure (sumChargeLaw μ κ):=by unfold sumChargeLaw;infer_instance
def chargeChar (μ:Measure ℕ)(θ:ℝ):ℂ:=∫k,latticePhase θ k ∂μ
theorem char_sum (μ κ:Measure ℕ)[IsProbabilityMeasure μ][IsProbabilityMeasure κ](θ:ℝ):
    chargeChar (sumChargeLaw μ κ) θ=chargeChar μ θ*chargeChar κ θ:=by
  have m:Measurable (fun q:ℕ×ℕ=>q.1+q.2):=by fun_prop
  unfold chargeChar sumChargeLaw
  rw [integral_map m.aemeasurable (measurable_of_countable (latticePhase θ)).aestronglyMeasurable]
  have add (a b:ℕ):latticePhase θ (a+b)=latticePhase θ a*latticePhase θ b:=by
    unfold latticePhase;rw [←Complex.exp_add];push_cast;congr 1;ring
  simp_rw [add];exact integral_prod_mul .. 
theorem norm_char (μ:Measure ℕ)[IsProbabilityMeasure μ](θ:ℝ):‖chargeChar μ θ‖≤1:=
  (norm_integral_le_integral_norm _).trans (by simp)

theorem char_near_one (μ:Measure ℕ)[IsProbabilityMeasure μ](θ:ℝ)
    (I:Integrable (fun k:ℕ=>(k:ℝ)) μ):
    ‖chargeChar μ θ-1‖≤|θ| *(∫k,(k:ℝ) ∂μ):=by
  have J:Integrable (latticePhase θ) μ:=(integrable_const (1:ℝ)).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ (fun k=>by simp))
  have E:chargeChar μ θ-1=∫k,latticePhase θ k-1 ∂μ:=by
    rw [integral_sub J (integrable_const (1:ℂ))];simp [chargeChar]
  rw [E]
  have L(k:ℕ):‖latticePhase θ k-1‖≤|θ| *(k:ℝ):=by
    have H:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=θ*(k:ℝ))
    have R:(Complex.I*(↑(θ*(k:ℝ)):ℂ))=(θ:ℂ)*((k:ℂ)*Complex.I):=by push_cast;ring
    simpa only [latticePhase,R,Real.norm_eq_abs,abs_mul,abs_of_nonneg (show (0:ℝ)≤(k:ℝ) from Nat.cast_nonneg k)] using H
  exact (norm_integral_le_integral_norm _).trans ((integral_mono (J.sub (integrable_const (1:ℂ))).norm
    (I.const_mul |θ|) L).trans_eq (integral_const_mul ..))

theorem padded_atom (μ κ:Measure ℕ)[IsProbabilityMeasure μ][IsProbabilityMeasure κ](n:ℕ)(θ:ℝ):
    atomIntegrand (sumChargeLaw μ κ) n θ=atomIntegrand μ n θ*chargeChar κ θ:=by
  change chargeChar (sumChargeLaw μ κ) θ*_=(chargeChar μ θ*_)*_
  rw [char_sum];ring
theorem padded_modulus (μ κ:Measure ℕ)[IsProbabilityMeasure μ][IsProbabilityMeasure κ](n:ℕ)(θ:ℝ):
    ‖atomIntegrand (sumChargeLaw μ κ) n θ‖≤‖atomIntegrand μ n θ‖:=by
  rw [padded_atom,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_char κ θ)

theorem pad_centered_limit (μ κ:ℕ→Measure ℕ) [∀j,IsProbabilityMeasure (μ j)] [∀j,IsProbabilityMeasure (κ j)]
    (n:ℕ→ℕ)(s:ℕ→ℝ)(sp:∀j,0<s j)(mean:∀j,Integrable (fun k:ℕ=>(k:ℝ)) (κ j))
    (small:Tendsto (fun j=>(∫k,(k:ℝ) ∂κ j)/s j) atTop (𝓝 0)) {t y:ℝ}
    (base:Tendsto (fun j=>(atomIntegrand (μ j) (n j) (t/s j)).re) atTop (𝓝 y)):
    Tendsto (fun j=>(atomIntegrand (sumChargeLaw (μ j) (κ j)) (n j) (t/s j)).re) atTop (𝓝 y):=by
  have lift(j): |(atomIntegrand (sumChargeLaw (μ j) (κ j)) (n j) (t/s j)).re-
      (atomIntegrand (μ j) (n j) (t/s j)).re|≤|t| *((∫k,(k:ℝ) ∂κ j)/s j):=by
    let a:=atomIntegrand (μ j) (n j) (t/s j)
    let c:=chargeChar (κ j) (t/s j)
    rw [padded_atom,←Complex.sub_re]
    change |(a*c-a).re|≤_
    rw [←mul_sub_one]
    have A:‖a‖≤1:=(atomIntegrand_norm ..).trans_le (norm_char ..)
    have B:=char_near_one (κ j) (t/s j) (mean j)
    calc _≤‖a*(c-1)‖:=Complex.abs_re_le_norm _
         _≤‖c-1‖:=by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) A
         _≤_:=B.trans_eq (by rw [abs_div,abs_of_pos (sp j)];ring)
  have diff:=squeeze_zero (fun _=>abs_nonneg _) lift (by simpa only [mul_zero] using small.const_mul |t|)
  have zero:=(tendsto_zero_iff_abs_tendsto_zero _).mpr diff
  convert zero.add base using 1
  · funext j;ring
  · rw [zero_add]

#print axioms pad_centered_limit
end KiwiLean.R007.BlockFourier
