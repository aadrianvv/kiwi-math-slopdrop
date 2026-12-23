import KiwiLean.R404.Dec23LeadingBandSqueeze
import KiwiLean.R404.Dec23BiasMeshProbability

/-! Choose an actual Bernoulli parameter with the prescribed size-scaled
argument. This includes oscillating bounded labels; clipping does not
affect the limit, and inversion is exact for every admissible p. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real
open scoped Topology

def leadingBias (n:ℕ) (x:ℝ): Icc (0:ℝ) 1 :=
  ⟨max 0 (min 1 (1/2+x*(n:ℝ)^(-(36/91:ℝ)))),le_max_left ..,max_le zero_le_one (min_le_left _ _)⟩

theorem leadingBias_eq {n:ℕ} {x:ℝ} (h:1/2+x*(n:ℝ)^(-(36/91:ℝ))∈Icc (0:ℝ) 1):
    (leadingBias n x:ℝ)=1/2+x*(n:ℝ)^(-(36/91:ℝ)):=by
  change max 0 (min 1 _) = _
  rw [min_eq_right h.2,max_eq_right h.1]

theorem leadingBias_argument {n:ℕ} (np:0<n) (p:Icc (0:ℝ) 1):leadingBias n (leadingArgument n p)=p:=by
  have v:0<(n:ℝ):=Nat.cast_pos.mpr np
  have e:1/2+leadingArgument n p*(n:ℝ)^(-(36/91:ℝ))=(p:ℝ):=by
    rw [leadingArgument,mul_assoc,←Real.rpow_add v,add_neg_cancel,Real.rpow_zero,mul_one];ring
  exact Subtype.ext ((leadingBias_eq (e.symm ▸ p.property)).trans e)

theorem leadingArgument_bias_eventually_eq {m:ℕ→ℕ} {v:ℕ→ℝ} {x:ℝ} (inf:Tendsto m atTop atTop)
    (conv:Tendsto v atTop (𝓝 x)):∀ᶠ n:ℕ in atTop,leadingArgument (m n) (leadingBias (m n) (v n))=v n:=by
  have zero: Tendsto (fun n=>(m n:ℝ)^(-(36/91:ℝ))) atTop (𝓝 0):=
    (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp inf)
  have cut:Tendsto (fun n=>1/2+v n*(m n:ℝ)^(-(36/91:ℝ))) atTop (𝓝 (1/2)):=by
    simpa only [mul_zero,add_zero] using (conv.mul zero).const_add (1/2)
  filter_upwards [cut.eventually (Ioo_mem_nhds (by norm_num:(0:ℝ)<1/2) (by norm_num:(1/2:ℝ)<1)),inf.eventually_gt_atTop 0] with n ok nn
  rw [leadingArgument,leadingBias_eq (Ioo_subset_Icc_self ok),add_sub_cancel_left,mul_assoc,←Real.rpow_add (Nat.cast_pos.mpr nn),neg_add_cancel,Real.rpow_zero,mul_one]

theorem leadingArgument_of_moving_bias {m:ℕ→ℕ} {v:ℕ→ℝ} {x:ℝ} (inf:Tendsto m atTop atTop)
    (conv:Tendsto v atTop (𝓝 x)):Tendsto (fun n=>leadingArgument (m n) (leadingBias (m n) (v n))) atTop (𝓝 x):=
  conv.congr' ((leadingArgument_bias_eventually_eq inf conv).mono (fun _ e=>e.symm))

end KiwiLean.R404.Triangular.RecordCross
end
