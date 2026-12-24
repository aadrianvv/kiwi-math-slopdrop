import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real
open scoped Topology

/-- The cutoff scales actually used in the signed-fragment test. The outer
annulus radius must be well *below* the diameter threshold bR; the inner
cell must still contain the support of the continuous collar. -/
theorem signed_mesh_scales {b:ℝ} (bp:0<b)(small:b≤1/8):
    ∀ᶠ R:ℝ in atTop,let s:=⌈b^3*R⌉₊+1;let t:=⌊b*R/8⌋₊;
      2≤s ∧ s≤t ∧ 4*(t:ℝ)<b*R ∧ b*R≤16*(t:ℝ) ∧ (s:ℝ)≤2*b^3*R ∧ b^3*R≤((s-1:ℕ):ℝ):=by
  filter_upwards [((tendsto_const_mul_atTop_of_pos (pow_pos bp 3)).mpr tendsto_id).eventually_ge_atTop (2:ℝ),
    ((tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id).eventually_ge_atTop (32:ℝ),eventually_gt_atTop (0:ℝ)] with R H big rp
  change 2≤b^3*R at H
  change 32≤b*R at big
  dsimp only
  let s:=⌈b^3*R⌉₊+1
  let t:=⌊b*R/8⌋₊
  have cp:0≤b^3*R:=by positivity
  have a:b^3*R≤(⌈b^3*R⌉₊:ℝ):=Nat.le_ceil _
  have u:(⌈b^3*R⌉₊:ℝ)<b^3*R+1:=Nat.ceil_lt_add_one cp
  have d:(t:ℝ)≤b*R/8:=Nat.floor_le (by positivity)
  have w:b*R/8<(t:ℝ)+1:=Nat.lt_floor_add_one _
  have sz:(s:ℝ)=(⌈b^3*R⌉₊:ℝ)+1:=Nat.cast_succ _
  have cut:b^3*R≤b*R/64:=by
    have B:=pow_le_pow_left₀ bp.le small 2
    have h:=mul_le_mul_of_nonneg_right B (mul_pos bp rp).le
    nlinarith only [h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)≤(s:ℝ) by linarith only [a,H,sz])
  · exact_mod_cast (show (s:ℝ)≤(t:ℝ) by linarith only [u,cut,big,w,sz])
  · change 4*(t:ℝ)<b*R
    linarith only [d,big]
  · change b*R≤16*(t:ℝ)
    linarith only [w,big]
  · change (s:ℝ)≤_
    linarith only [sz,u,H]
  · simpa only [Nat.add_sub_cancel] using a

#print axioms signed_mesh_scales
end KiwiLean.R404.Triangular.RecordCross
end
