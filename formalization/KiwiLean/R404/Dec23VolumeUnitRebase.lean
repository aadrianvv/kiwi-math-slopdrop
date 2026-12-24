import KiwiLean.R404.Dec23LeadingBias
import KiwiLean.R404.FlooredVolumeGrid
/-! Genuine reindexing at a nonzero signed bias. Every volume/parameter
path is the same Bernoulli configuration observed from either the -1 or
the +1 reference clock. The floor does not require the unknown one-arm
units to agree, nor an assumption of convergence at all real biases. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric
open scoped ENNReal Topology

def anchorVolume (c:ℝ)(n:ℕ):ℕ:=⌊(n:ℝ)*c⌋₊

theorem anchorVolume_grows {c:ℝ}(cp:0<c):Tendsto (anchorVolume c) atTop atTop:=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const cp)

theorem anchorVolume_ratio {c:ℝ}(cp:0<c):
    Tendsto (fun n:ℕ=>(anchorVolume c n:ℝ)/(n:ℝ)) atTop (𝓝 c):=by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have inv:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),inv.eventually (eventually_lt_nhds ep)] with n np small
  rw [Real.dist_eq]
  exact (floor_grid_error (Nat.cast_pos.mpr np) cp.le).trans_lt small

theorem anchorVolume_argument {c x:ℝ}(cp:0<c)(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1)(grow:Tendsto m atTop atTop)
    (arg:Tendsto (fun i=>leadingArgument (m i) (p i)) atTop (𝓝 x)):
    Tendsto (fun i=>leadingArgument (anchorVolume c (m i)) (p i)) atTop (𝓝 (x*c^(36/91:ℝ))):=by
  have ratio:=((anchorVolume_ratio cp).comp grow).rpow_const (p:=36/91) (Or.inl cp.ne')
  apply (arg.mul ratio).congr'
  filter_upwards [grow.eventually_gt_atTop 0] with i pos
  have mp:0<(m i:ℝ):=Nat.cast_pos.mpr pos
  change (((p i:ℝ)-1/2)*(m i:ℝ)^(36/91:ℝ))*((anchorVolume c (m i):ℝ)/(m i:ℝ))^(36/91:ℝ)=
    ((p i:ℝ)-1/2)*(anchorVolume c (m i):ℝ)^(36/91:ℝ)
  rw [Real.div_rpow (Nat.cast_nonneg _) mp.le]
  field_simp [(Real.rpow_pos_of_pos mp (36/91:ℝ)).ne']

theorem signed_volume_unit {x:ℝ}(nx:x≠0):
    ∃c:ℝ,0<c ∧ x*c^(36/91:ℝ)=(if 0<x then 1 else -1):=by
  have ax:0 < |x|:=abs_pos.mpr nx
  let c:=|x| ^ (-(91/36:ℝ))
  have cp:0<c:=Real.rpow_pos_of_pos ax _
  have exponent:(-(91/36:ℝ))*(36/91)= -1:=by norm_num
  have eq:c^(36/91:ℝ)=|x|⁻¹:=by
    change (|x| ^ (-(91/36:ℝ)))^(36/91:ℝ)=_
    rw [←Real.rpow_mul ax.le,exponent,Real.rpow_neg_one]
  refine ⟨c,cp,?_⟩
  rw [eq]
  by_cases xp:0<x
  · rw [ite_eq_left xp,abs_of_pos xp,mul_inv_cancel₀ nx]
  · have xn:x<0:=lt_of_le_of_ne (not_lt.mp xp) nx
    rw [ite_eq_right xp,abs_of_neg xn,inv_neg,mul_neg,mul_inv_cancel₀ nx]

#print axioms anchorVolume_argument
#print axioms signed_volume_unit
end KiwiLean.R404.Triangular.RecordCross
end
