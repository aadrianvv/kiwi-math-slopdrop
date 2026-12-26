import KiwiLean.R007.SideGaussianTails
import KiwiLean.R007.SideModeLocation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Global exponential frequency of nonmacroscopic Durfee sides, at
the genuine varying Boltzmann parameter. The estimate can pay any
fixed power loss from normalizing a rare numerator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal Topology

theorem real_mode_tail (q:Tilt)(L:ℕ)(lp:0<L):
    (sideLaw q).real {n|sideMode q+L≤n ∨ n+L≤sideMode q} ≤
      2*(q:ℝ)^(L*(L-1))/(1-(q:ℝ)^L):=by
  let r:=ENNReal.ofReal (q:ℝ)
  have f:r^L<1:=by
    rw [←ENNReal.ofReal_pow q.property.1.le,←ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (pow_lt_one₀ q.property.1.le q.property.2 lp.ne')
  have ne:(2*r^(L*(L-1))/(1-r^L):ℝ≥0∞)≠⊤:=ENNReal.div_ne_top (by dsimp[r];finiteness) (tsub_pos_of_lt f).ne'
  have H:=ENNReal.toReal_mono ne (side_tail_bound q L)
  rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_sub_of_le f.le ENNReal.one_ne_top,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_pow] at H
  simpa only[measureReal_def,r,ENNReal.toReal_ofReal q.property.1.le] using H

def offMacro (ε M:ℝ):Set ℕ:={d|ε*M≤|(d:ℝ)-M*log 2|}

theorem genuine_macro_tail {ε M:ℝ}(ep:0<ε)(mp:0<M)(big:8≤ε*M):
    (sideLaw (expTilt M mp)).real (offMacro ε M) ≤
      2*exp (-(ε^2/16)*M)/(1-exp (-ε/4)):=by
  let L:=⌊ε*M/2⌋₊
  let q:=expTilt M mp
  let m:=sideMode q
  have K:(L:ℝ)≤ε*M/2:=Nat.floor_le (by positivity)
  have J:ε*M/2<(L:ℝ)+1:=Nat.lt_floor_add_one _
  have KL:0<(L:ℝ):=by linarith
  have lp:0<L:=by exact_mod_cast KL
  have E:|(m:ℝ)-M*log 2|<1:=durfee_mode_location M mp
  have incl:offMacro ε M⊆{n|m+L≤n ∨ n+L≤m}:=by
    intro d hd
    change ε*M≤|(d:ℝ)-M*log 2| at hd
    rcases le_abs.mp hd with pos|neg
    · left;exact_mod_cast (show (m:ℝ)+(L:ℝ)≤(d:ℝ) by linarith only[K,big,pos,(abs_lt.mp E).2])
    · right;exact_mod_cast (show (d:ℝ)+(L:ℝ)≤(m:ℝ) by linarith only[K,big,neg,(abs_lt.mp E).1])
  have H:=(measureReal_mono (μ:=sideLaw q) incl).trans (real_mode_tail q L lp)
  have P:(q:ℝ)^L≤exp (-ε/4):=by
    rw [expTilt_pow,exp_le_exp,div_le_iff₀ mp];linarith only[J,big]
  have Q:(q:ℝ)^(L*(L-1))≤exp (-(ε^2/16)*M):=by
    rw [expTilt_pow,exp_le_exp,div_le_iff₀ mp,Nat.cast_mul,Nat.cast_sub (show 1≤L by omega),Nat.cast_one]
    have K1:ε*M/4≤(L:ℝ):=by linarith only[J,big]
    have K2:ε*M/4≤(L:ℝ)-1:=by linarith only[J,big]
    have Z:=mul_le_mul K1 K2 (by positivity:0≤ε*M/4) KL.le
    nlinarith only[Z]
  have den:0<1-exp (-ε/4):=sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact H.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left Q (by norm_num)) den (sub_le_sub_left P 1))

theorem every_power_negligible (M:ℕ→ℝ)(p:∀n,0<M n)(hi:Tendsto M atTop atTop){ε:ℝ}(ep:0<ε)(a:ℝ):
    Tendsto (fun n=>(M n)^a*(sideLaw (expTilt (M n) (p n))).real (offMacro ε (M n)))
      atTop (𝓝 0):=by
  let c:=ε^2/16
  have C:0<c:=by dsimp[c];positivity
  have H:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a c C).comp hi).mul_const (2/(1-exp (-ε/4)))
  rw [zero_mul] at H
  apply squeeze_zero' (Eventually.of_forall fun n=>mul_nonneg (Real.rpow_nonneg (p n).le _) measureReal_nonneg) _ H
  filter_upwards [(hi.const_mul_atTop ep).eventually_ge_atTop 8] with n hn
  have B:=mul_le_mul_of_nonneg_left (genuine_macro_tail ep (p n) hn) (Real.rpow_nonneg (p n).le a)
  exact B.trans_eq (by dsimp [c,Function.comp_def];ring)

#print axioms genuine_macro_tail
#print axioms every_power_negligible
end KiwiLean.R007.SideCLT

