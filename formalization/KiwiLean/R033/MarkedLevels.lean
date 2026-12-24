import KiwiLean.R033.ConfigProbability
import KiwiLean.R033.MarkHolder
/-! Multiplicative bridge from the actual ordinary block second moment
and a sharp rare-event barrier price to the summable configuration rate.
The full tail level is an ordinary event, not an independence ansatz. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
theorem level_square_markov {Y:Type} [MeasurableSpace Y] (ν:Measure Y)[IsFiniteMeasure ν]
    (e:Y→ℝ)(I:Integrable (fun y=>e y^2) ν){F:Set Y}(mf:MeasurableSet F){d:ℝ}(dp:0<d)
    (lo:∀y∈F,d≤e y):
    ν.real F≤(∫y,e y^2 ∂ν)/d^2:=by
  apply (le_div_iff₀ (sq_pos_of_pos dp)).mpr
  have B:=setIntegral_mono_on (μ:=ν) (s:=F) (f:=fun _:Y=>d^2) (g:=fun y:Y=>e y^2)
      (integrable_const _).integrableOn I.integrableOn mf (fun y h=>pow_le_pow_left₀ dp.le (lo y h) 2)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at B
  exact B.trans (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun y=>sq_nonneg (e y)) I)

theorem marked_level_factor {v y L a r:ℝ} (vp:0<v)(y1:1≤y)(l0:0≤L)(a0:0≤a):
    (1+2*y*v)^a*(L/(y*v)^2)^r≤(1+2*v)^a*(L/v^2)^r*y^(a-2*r):=by
  have yp:0<y:=zero_lt_one.trans_le y1
  have major:1+2*y*v≤y*(1+2*v):=by nlinarith only [y1]
  have low:0≤1+2*y*v:=by positivity
  have E:L/(y*v)^2=(L/v^2)/(y^2):=by ring
  rw [E,Real.div_rpow (div_nonneg l0 (sq_nonneg v)) (sq_nonneg y)]
  have t:=Real.rpow_le_rpow low major a0
  rw [Real.mul_rpow yp.le (by positivity)] at t
  apply (mul_le_mul_of_nonneg_right t (div_nonneg (rpow_nonneg (div_nonneg l0 (sq_nonneg v)) _) (rpow_nonneg (sq_nonneg y) _))).trans_eq
  rw [Real.rpow_sub yp,show y^(2*r)=(y^2)^r by simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul yp.le 2 r]
  ring

theorem dyadic_level_factor {a r:ℝ}(gap:a<2*r):
    ∃s:ℝ,0<s ∧ s<1 ∧ ∀k:ℕ,((2:ℝ)^k)^(a-2*r)=(s^2)^k:=by
  let s:ℝ:=(2:ℝ)^((a-2*r)/2)
  have st: s^2=(2:ℝ)^(a-2*r):=by
    dsimp only [s];rw [←Real.rpow_mul_natCast (by norm_num)]
    congr 1;push_cast;ring
  refine ⟨s,Real.rpow_pos_of_pos (by norm_num) _,Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith),?_⟩
  intro k
  rw [st,←Real.rpow_natCast_mul (by norm_num),mul_comm (k:ℝ),Real.rpow_mul_natCast (by norm_num)]
#print axioms level_square_markov
#print axioms marked_level_factor
#print axioms dyadic_level_factor
end KiwiLean.R033
