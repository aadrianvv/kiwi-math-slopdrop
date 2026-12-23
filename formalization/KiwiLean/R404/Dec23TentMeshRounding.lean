import KiwiLean.R404.Dec23ContinuousTentAverage
import KiwiLean.R404.FlooredVolumeGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Genuine continuum tent calibration for a finite integer width. The
rounding costs O(1/n) uniformly in *all* cluster sizes, even before any
percolation estimate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real
open scoped ENNReal Topology BigOperators Classical

def physicalTentWidth (n:ℕ)(v:ℝ):ℕ:=⌊(n:ℝ)*v⌋₊

theorem physical_width_ratio {v:ℝ}(vp:0<v):
    Tendsto (fun n:ℕ=>(physicalTentWidth n v:ℝ)/(n:ℝ)) atTop (𝓝 v):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have inv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),inv.eventually (eventually_lt_nhds ep)] with n np small
  rw [Real.dist_eq]
  exact (floor_grid_error (Nat.cast_pos.mpr np) vp.le).trans_lt small

theorem physical_width_positive {v:ℝ}(vp:0<v):∀ᶠ n:ℕ in atTop,0<physicalTentWidth n v:=by
  filter_upwards [(physical_width_ratio vp).eventually (eventually_gt_nhds vp)] with n pos
  by_contra! h
  have z:=Nat.eq_zero_of_le_zero h
  rw [z,Nat.cast_zero,zero_div] at pos;exact pos.false

theorem tent_scale_error {a b:ℝ}(ap:0<a)(ab:a≤b)(gap:b≤a+1)(x:ℝ):
    |volumeTent (x/a)-volumeTent (x/b)|≤2/a:=by
  have bp:=ap.trans_le ab
  rcases le_or_gt x 0 with low|low
  · rw [volumeTent_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg low ap.le)),volumeTent_zero (Or.inl (div_nonpos_of_nonpos_of_nonneg low bp.le)),sub_self,abs_zero]
    positivity
  rcases le_or_gt (2*b) x with high|high
  · have H:2≤x/a:=(le_div_iff₀ ap).mpr (by linarith only [high,ab])
    rw [volumeTent_zero (Or.inr H),volumeTent_zero (Or.inr ((le_div_iff₀ bp).mpr high)),sub_self,abs_zero]
    positivity
  apply (volumeTent_lipschitz _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_left low.le ap ab))]
  have eq:x/a-x/b=(x/b)*((b-a)/a):=by field_simp [ap.ne',bp.ne'];ring
  rw [eq]
  calc _≤2*(1/a):=mul_le_mul ((div_le_iff₀ bp).mpr high.le) (div_le_div_of_nonneg_right (by linarith only [gap]) ap.le)
                     (div_nonneg (sub_nonneg.mpr ab) ap.le) (by norm_num)
       _= _:=by ring

theorem fixed_tent_error {n:ℕ}{v:ℝ}(np:0<n)(vp:0<v)(width:0<physicalTentWidth n v)(k:ℝ):
    |volumeTent ((k-(n:ℝ))/(physicalTentWidth n v:ℝ))-volumeTent ((k/(n:ℝ)-1)/v)|≤2/(physicalTentWidth n v:ℝ):=by
  have nr:0<(n:ℝ):=Nat.cast_pos.mpr np
  have E:(k/(n:ℝ)-1)/v=(k-(n:ℝ))/((n:ℝ)*v):=by field_simp [nr.ne',vp.ne']
  rw [E]
  exact tent_scale_error (Nat.cast_pos.mpr width) (Nat.floor_le (mul_nonneg nr.le vp.le)) (Nat.lt_floor_add_one _).le _

theorem normalized_tent_rounding {v:ℝ}(vp:0<v):
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*(2/(physicalTentWidth n v:ℝ))) atTop (𝓝 0):=by
  have decay:Tendsto (fun n:ℕ=>(n:ℝ)^(-(86/91:ℝ))) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<86/91)).comp tendsto_natCast_atTop_atTop
  have H:=((decay.const_mul 2).div (physical_width_ratio vp) vp.ne')
  rw [mul_zero,zero_div] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),physical_width_positive vp] with n pos wp
  have nr:0<(n:ℝ):=Nat.cast_pos.mpr pos
  have wr:0<(physicalTentWidth n v:ℝ):=Nat.cast_pos.mpr wp
  change (2*(n:ℝ)^(-(86/91:ℝ)))/((physicalTentWidth n v:ℝ)/(n:ℝ))=_
  have eq:(n:ℝ)^(-(86/91:ℝ))*(n:ℝ)=(n:ℝ)^(5/91:ℝ):=by
    rw [←Real.rpow_add_one nr.ne'];norm_num
  rw [←eq];field_simp [nr.ne',wr.ne'];ring

#print axioms physical_width_ratio
#print axioms fixed_tent_error
#print axioms normalized_tent_rounding
end KiwiLean.R404.Triangular.RecordCross
end
