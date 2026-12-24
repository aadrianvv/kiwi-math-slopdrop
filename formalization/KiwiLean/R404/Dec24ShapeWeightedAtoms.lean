import KiwiLean.R404.Dec24ShapeTerminalEnergy
import KiwiLean.R404.MeasuredShell
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Fourier inversion applies to the actual signed weighted volume atoms,
not to products of an independent mark with a scalar characteristic
function. These identities also serve arbitrary bounded volume tests. -/
noncomputable section
namespace KiwiLean.R404
open Set Filter MeasureTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators

theorem hasSum_fiber_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} {V : Ω→ℕ∞} (sm : MeasurableSet S) (vm : Measurable V)
    {𝕜 : Type*} [RCLike 𝕜] (g : Ω→𝕜) (f : ℕ→𝕜)
    (hi : IntegrableOn (fun ω=>g ω * f (V ω).toNat) (finiteShell S V) μ) :
    HasSum (fun n => (∫ω in shellFiber S V n,g ω ∂μ)*f n)
      (∫ω in finiteShell S V,g ω*f (V ω).toNat ∂μ) := by
  have he (n : ℕ) : (∫ω in shellFiber S V n,g ω*f (V ω).toNat ∂μ) =
      (∫ω in shellFiber S V n,g ω ∂μ)*f n := by
    calc
      _ = ∫ω in shellFiber S V n,g ω*f n ∂μ := by
        apply setIntegral_congr_fun (shellFiber_measurable sm vm n)
        intro ω hw
        change g ω*f (V ω).toNat=g ω*f n
        rw [show V ω=(n:ℕ∞) from hw.2,ENat.toNat_natCast]
      _ = _ := integral_mul_const ..
  rw [←shellFiber_iUnion] at hi ⊢
  simp_rw [←he]
  exact hasSum_integral_iUnion (shellFiber_measurable sm vm) (shellFiber_pairwise S V) hi

theorem summable_abs_fiber_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} {V : Ω→ℕ∞} (sm : MeasurableSet S) (vm : Measurable V)
    {g : Ω→ℝ} (hi : IntegrableOn g (finiteShell S V) μ) :
    Summable (fun n => |∫ω in shellFiber S V n,g ω ∂μ|) := by
  have hiAbs : IntegrableOn (fun ω=>‖g ω‖*(1:ℝ)) (finiteShell S V) μ := by
    simp only [mul_one,IntegrableOn]
    exact hi.norm
  have ha := hasSum_fiber_weight (μ:=μ) sm vm (fun ω=>‖g ω‖) (fun _ : ℕ=>(1:ℝ)) hiAbs
  simp only [mul_one] at ha
  exact Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun n=>by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ:=μ.restrict (shellFiber S V n)) g) ha.summable

namespace Triangular
def markedPolyAtom (p : Set.Icc (0:ℝ) 1) (r : ℝ) {m : ℕ}
    (L : Finset (Fin m→Site)) (w : (Fin m→Site)→ℝ) (n : ℕ) : ℝ :=
  ∫ω in shellFiber (terminalShell clusterRadius r) clusterVolume n, shapePoly L w ω ∂siteLaw p

theorem shapePoly_coe_complex {m : ℕ} (L : Finset (Fin m→Site)) (w : (Fin m→Site)→ℝ) (ω : Config) :
    shapePoly L (fun x=>(w x:ℂ)) ω=Complex.ofReal (shapePoly L w ω) := by
  simp only [shapePoly,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ω∈jointOrigin x <;> simp [h]

theorem markedPolyAtom_summable (p : Set.Icc (0:ℝ) 1) (r : ℝ) {m : ℕ}
    (L : Finset (Fin m→Site)) (w : (Fin m→Site)→ℝ) :
    Summable (fun n=>|markedPolyAtom p r L w n|) :=
  summable_abs_fiber_weight (terminalShell_measurable measurable_clusterRadius r) measurable_clusterVolume
    (integrable_shapePoly L w (siteLaw p)).integrableOn

theorem markedPolyAtom_characteristic (p : Set.Icc (0:ℝ) 1) (r : ℝ) {m : ℕ}
    (L : Finset (Fin m→Site)) (w : (Fin m→Site)→ℝ) (θ : ℝ) :
    shellCharacteristic (markedPolyAtom p r L w) θ=markedCF p r L (fun x=>(w x:ℂ)) θ := by
  have hh := hasSum_fiber_weight (μ:=siteLaw p) (terminalShell_measurable measurable_clusterRadius r)
    measurable_clusterVolume (shapePoly L (fun x=>(w x:ℂ))) (latticePhase θ)
    (integrable_shapeFourier L (fun x=>(w x:ℂ)) p θ).integrableOn
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro n
  simp only [shapePoly_coe_complex,integral_complex_ofReal,markedPolyAtom,latticePhase]

#print axioms markedPolyAtom_characteristic
#print axioms markedPolyAtom_summable
end Triangular
end KiwiLean.R404
end
