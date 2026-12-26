import KiwiLean.S0009.Solid

/-! Choose the peak level by its exact price, instead of using an
asymptotic expansion in iterated logarithms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

def tipFee (x : ℝ) :=
  exp (-x)+blockConstant*(1+(4*x+1)*(x/3))*exp (-(x/3))

lemma tipFee_small : Tendsto tipFee atTop (𝓝 0) := by
  have B : Tendsto (fun x : ℝ => x/3) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have D := tendsto_exp_neg_atTop_nhds_zero.comp B
  have E := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp B
  have F := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp B
  have T := tendsto_exp_neg_atTop_nhds_zero.add
    ((D.add ((F.const_mul 12).add E)).const_mul blockConstant)
  simp only [mul_zero,add_zero,Function.comp_def,pow_one] at T
  apply T.congr'
  exact Eventually.of_forall fun x => by unfold tipFee;ring

def pastSlope := 36*blockConstant*exp 2

lemma pastSlope_pos : 0 < pastSlope := by
  have := blockConstant_pos
  unfold pastSlope
  positivity

lemma fee_compare {x y H : ℝ} (p : 128 ≤ x) (q : 2*x ≤ y) (u : H ≤ y^2+4) :
    pastFee H x ≤ pastSlope*(y^2*(x*exp (-x)))+tipFee x := by
  have B := blockConstant_pos
  have E : (1+H)*(x-2) ≤ 2*y^2*x := by
    exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
  have D := mul_le_mul_of_nonneg_right E
    (show 0 ≤ 18*blockConstant*exp 2*exp (-x) by positivity)
  unfold pastFee pastSlope tipFee
  rw [show -(x-2)=2+ -x by ring,exp_add]
  linarith

lemma level_choice {m ε : ℝ} (mp : 0 < m) (ep : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∃ x : ℝ, m ≤ x ∧ 2*x ≤ y ∧ y^2*(x*exp (-x)) = ε := by
  have P : 0 < m*exp (-m) := by positivity
  have L : Tendsto (fun y : ℝ => y^2*(m*exp (-m))) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_mul_const P
  have B : Tendsto (fun y : ℝ => y/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have U : Tendsto (fun y : ℝ => y^2*(y/2*exp (-(y/2)))) atTop (𝓝 0) := by
    have H := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp B).const_mul 4
    rw [mul_zero] at H
    exact H.congr' (Eventually.of_forall fun y => by simp only [Function.comp_def];ring)
  filter_upwards [eventually_ge_atTop (2*m),L.eventually (eventually_ge_atTop ε),
    U.eventually (ge_mem_nhds ep)] with y h e f
  let G (x : ℝ) := y^2*(x*exp (-x))
  have C : Continuous G := by unfold G;fun_prop
  obtain ⟨x,⟨a,b⟩,d⟩ := intermediate_value_Icc' (show m ≤ y/2 by linarith)
    C.continuousOn (show ε ∈ Icc (G (y/2)) (G m) from ⟨f,e⟩)
  exact ⟨x,a,by linarith,d⟩

def goodRate := atomConstant/2
def paid := goodRate/(2*smoothConstant*pastSlope)

lemma goodRate_pos : 0 < goodRate := half_pos atomConstant_pos
lemma paid_pos : 0 < paid := div_pos goodRate_pos
  (mul_pos (mul_pos (by norm_num) smoothConstant_pos) pastSlope_pos)

theorem calibrated :
    ∀ᶠ y : ℝ in atTop, ∃ x : ℝ, 128 ≤ x ∧ 2*x ≤ y ∧ y^2*(x*exp (-x)) = paid ∧
      (∀ H : ℝ, 0 ≤ H → H ≤ y^2+4 → smoothConstant*pastFee H x ≤ goodRate) ∧
      (∀ V : Tilt, V.speed*x ≤ 1/8 → ∀ r : ℕ,
        localConstant (exp (-10)/160)*x*exp (-x) ≤ V.experiment.real (V.GoodKilled x r)) := by
  have S := smoothConstant_pos
  have G := goodRate_pos
  have B := pastSlope_pos
  have H := tipFee_small.eventually (ge_mem_nhds
    (show 0 < goodRate/(2*smoothConstant) by positivity))
  obtain ⟨m,h⟩ := eventually_atTop.1 ((eventually_ge_atTop (128:ℝ)).and (H.and good_killed))
  have mp := (h m le_rfl).1
  filter_upwards [level_choice (by linarith : 0 < m) paid_pos] with y hy
  obtain ⟨x,a,b,d⟩ := hy
  obtain ⟨p,l,r⟩ := h x a
  refine ⟨x,p,b,d,?_,r⟩
  intro u _ e
  apply (mul_le_mul_of_nonneg_left (fee_compare p b e) S.le).trans
  rw [d]
  have F : pastSlope*paid = goodRate/(2*smoothConstant) := by unfold paid;field_simp
  rw [F]
  linarith [(le_div_iff₀ (by positivity : 0 < 2*smoothConstant)).mp l,
    div_mul_cancel₀ goodRate (by positivity : 2*smoothConstant ≠ 0)]

end Tilt
end KiwiLean.S0009
