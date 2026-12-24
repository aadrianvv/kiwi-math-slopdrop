import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! Monitor all physical x in [1,N], then take one independent product.
Both assertions are independent of any Gaussian spectral theorem. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
theorem physical_power_pair {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    (U:ℝ→ℝ→Ω→ℝ) {θ C:ℝ}
    (H:Tendsto (fun t=>exp (θ*t)*P.real {w|∀s∈Icc 0 t,0≤U t s w}) atTop (𝓝 C)):
    let A:=fun N:ℝ=>{w|∀x∈Icc 1 N,0≤U (log N) (log x) w}
    Tendsto (fun N=>N^θ*P.real (A N)) atTop (𝓝 C) ∧
    Tendsto (fun N=>N^(2*θ)*(P.prod P).real (A N ×ˢ A N)) atTop (𝓝 (C^2)) := by
  intro A
  have scale (N : ℝ) (hN : 1≤N) : A N = {w | ∀ t ∈ Icc 0 (log N), 0≤U (log N) t w} := by
    ext w
    constructor
    · intro hw t ht
      have hx : exp t∈Icc 1 N := ⟨one_le_exp ht.1,(exp_le_exp.mpr ht.2).trans_eq (exp_log (zero_lt_one.trans_le hN))⟩
      simpa only [log_exp] using hw (exp t) hx
    · intro hw y hy
      exact hw (log y) ⟨log_nonneg hy.1,log_le_log (zero_lt_one.trans_le hy.1) hy.2⟩
  have lim : Tendsto (fun N : ℝ => N^θ*P.real (A N)) atTop (𝓝 C) := by
    refine (H.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
    rw [Function.comp_apply,scale N hN,rpow_def_of_pos (zero_lt_one.trans_le hN)]
    rw [mul_comm (log N) θ]
  refine ⟨lim,(lim.pow 2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with N hN
  have ep : (N^θ)^2 = N^(2*θ) := by
    rw [←Real.rpow_mul_natCast (zero_lt_one.trans_le hN).le θ 2]
    congr 1
    push_cast
    ring
  rw [mul_pow,ep,measureReal_def,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,pow_two]
#print axioms physical_power_pair
end KiwiLean.R007.Gaussian
