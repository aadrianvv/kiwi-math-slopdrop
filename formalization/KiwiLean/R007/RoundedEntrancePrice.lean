import KiwiLean.R007.FreshLeftSeed
import KiwiLean.R007.ExponentialRounding
/-! For the *actual* geometric singleton kept independent from the wall,
all entrance cuts reduce to one rounded exponential tail. The price is
uniformly within its lattice spacing of exp(-max(B,0)), even after
the environment is restricted by a rare event on all other variables. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.FreshSeed
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.R007.BlockFourier
open scoped ENNReal

def latticeThreshold (h x:ℝ):ℝ:=(⌈x/h⌉₊:ℝ)*h

theorem rounded_seed_survival {h:ℝ}(hp:0<h)(b:ℝ):
    unitExp {x:ℝ|b≤(rounded h x:ℝ)*h}=ENNReal.ofReal (exp (-latticeThreshold h b)):=by
  have E:{x:ℝ|b≤(rounded h x:ℝ)*h}=ᵐ[unitExp] Ici (latticeThreshold h b):=by
    filter_upwards [unitExp_nonnegative] with x hx
    apply propext
    change b≤(⌊x/h⌋₊:ℝ)*h ↔ (⌈b/h⌉₊:ℝ)*h≤x
    rw [←div_le_iff₀ hp,←Nat.ceil_le,Nat.le_floor_iff (div_nonneg hx hp.le),le_div_iff₀ hp]
  rw [measure_congr E]
  have H:=exp_seed_survival (latticeThreshold h b)
  have nn:0≤latticeThreshold h b:=by dsimp only [latticeThreshold];positivity
  simpa only [unitExp,max_eq_left nn] using H

theorem lattice_threshold_error {h:ℝ}(hp:0<h)(b:ℝ):
    max b 0≤latticeThreshold h b ∧ latticeThreshold h b≤max b 0+h:=by
  have nn:0≤latticeThreshold h b:=by dsimp only [latticeThreshold];positivity
  refine ⟨max_le ((div_le_iff₀ hp).mp (Nat.le_ceil (b/h))) nn,?_⟩
  by_cases hb:0≤b
  · rw [max_eq_left hb]
    have K:= (lt_div_iff₀ hp).mp (show (⌈b/h⌉₊:ℝ)<(b+h)/h by
      rw [add_div,div_self hp.ne'];exact Nat.ceil_lt_add_one (div_nonneg hb hp.le))
    exact K.le
  · rw [max_eq_right (not_le.mp hb).le,latticeThreshold,
      Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (not_le.mp hb).le hp.le)]
    simpa using hp.le

theorem rounded_seed_price_error {h:ℝ}(hp:0<h)(b:ℝ):
    0≤exp (-max b 0)-exp (-latticeThreshold h b) ∧
    exp (-max b 0)-exp (-latticeThreshold h b)≤h:=by
  let m:=max b 0
  let r:=latticeThreshold h b
  obtain ⟨lo,hi⟩:=lattice_threshold_error hp b
  have hm:0≤m:=le_max_right _ _
  have minus:exp (-m)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr hm)
  have gap:0≤1-exp (m-r):=sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr lo))
  have small:1-exp (m-r)≤r-m:=by linarith only [add_one_le_exp (m-r)]
  change 0≤exp (-m)-exp (-r) ∧ exp (-m)-exp (-r)≤h
  have id:exp (-m)-exp (-r)=exp (-m)*(1-exp (m-r)):=by
    rw [mul_sub,mul_one,←exp_add];congr 2;ring
  rw [id]
  exact ⟨mul_nonneg (exp_pos _).le gap,((mul_le_mul_of_nonneg_right minus gap).trans_eq (one_mul _)).trans
    (small.trans (sub_le_iff_le_add.mpr (by simpa only [add_comm h m] using hi)))⟩

theorem rounded_seed_environment {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    {B:Ω→ℝ}(m:Measurable B){h:ℝ}(hp:0<h):
    (μ.prod unitExp) {z:Ω×ℝ|B z.1≤(rounded h z.2:ℝ)*h}=
      ∫⁻x,ENNReal.ofReal (exp (-latticeThreshold h (B x))) ∂μ:=by
  have me:MeasurableSet {z:Ω×ℝ|B z.1≤(rounded h z.2:ℝ)*h}:=
    measurableSet_le (m.comp measurable_fst) ((((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp (measurable_rounded h)).comp measurable_snd).mul_const h)
  rw [Measure.prod_apply me]
  exact lintegral_congr (fun x=>rounded_seed_survival hp (B x))

#print axioms rounded_seed_survival
#print axioms rounded_seed_price_error
#print axioms rounded_seed_environment
end KiwiLean.R007.FreshSeed
