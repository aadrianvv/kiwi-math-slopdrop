import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! The continuous-parameter dyadic joining step for Gaussian persistence.
A genuine limiting ratio of the two consecutive intervals is enough: the
existence of a limiting prefactor on individual intervals is a conclusion,
not an assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter Real
open scoped Topology

theorem dyadic_sewing (f:ℝ→ℝ) (D:ℝ) (sublinear:Tendsto (fun t=>f t/t) atTop (𝓝 0))
    (join:Tendsto (fun t=>f (2*t)-2*f t) atTop (𝓝 D)) : Tendsto f atTop (𝓝 (-D)) := by
  let g:=fun t=>f t+D
  have gr:Tendsto (fun t=>g t/t) atTop (𝓝 0):=by
    simpa only [g,add_div,add_zero,id_eq] using sublinear.add (tendsto_id.const_div_atTop D)
  have gd:Tendsto (fun t=>g (2*t)-2*g t) atTop (𝓝 0):=by
    convert join.sub_const D using 1
    · funext t;dsimp [g];ring
    · simp
  rw [Metric.tendsto_atTop]
  intro ε pos
  have ep:0<ε/2:=by positivity
  obtain ⟨N,hN⟩:=eventually_atTop.1 (gd.abs.eventually_lt_const (show |(0:ℝ)|<ε/2 by simpa using ep))
  have one (t:ℝ) (ht:N≤t) : 2*|g t|≤ |g (2*t)|+ε/2 := by
    calc 2*|g t|= |g (2*t)-(g (2*t)-2*g t)| := by
            rw [show g (2*t)-(g (2*t)-2*g t)=2*g t by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
         _ ≤ |g (2*t)|+|g (2*t)-2*g t|:=abs_sub _ _
         _ ≤ _:=add_le_add_right (hN t ht).le _
  have estimate (k:ℕ) : ∀ t:ℝ,N≤t→0<t→|g t| ≤ ε/2 + |g ((2:ℝ)^k*t)|/2^k := by
    induction k with
    | zero=>intro t _ _;simpa using ep.le
    | succ k ih=>
      intro t ht pt
      have up:=ih (2*t) (by linarith) (by positivity)
      have lo:=one t ht
      rw [pow_succ,show (2:ℝ)^k*2*t=2^k*(2*t) by ring]
      have halves (x:ℝ):x/((2:ℝ)^k*2)= (x/2^k)/2:=by ring
      rw [halves]
      linarith
  refine ⟨max N 1,fun t ht=>?_⟩
  have pn:N≤t:=(le_max_left _ _).trans ht
  have pt:0<t:=lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  have p2:Tendsto (fun k:ℕ=>(2:ℝ)^k*t) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const pt
  have zero:Tendsto (fun k:ℕ=>|g ((2:ℝ)^k*t)|/2^k) atTop (𝓝 0):=by
    have H: Tendsto (fun k:ℕ=>g ((2:ℝ)^k*t)/2^k) atTop (𝓝 0):=by
      convert (gr.comp p2).mul_const t using 1
      · funext k;dsimp only [Function.comp_def];field_simp
      · simp
    simpa only [abs_zero,abs_div,abs_of_nonneg (by positivity : 0≤(2:ℝ)^_)] using H.abs
  have lim:= (tendsto_const_nhds (x:=ε/2)).add zero
  have h:=le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun k=>estimate k t pn pt)
  rw [Real.dist_eq,sub_neg_eq_add]
  exact (by simpa only [add_zero,g] using h : |f t+D|≤ε/2).trans_lt (by linarith)
#print axioms dyadic_sewing
end KiwiLean.R033
