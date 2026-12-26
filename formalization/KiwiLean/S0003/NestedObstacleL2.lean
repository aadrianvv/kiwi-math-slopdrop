import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! Multiplying by any [0,1] collar cutoff does not increase distance
to an L² function vanishing on that collar. The mass of a physical
approximant in the collar is controlled by its *actual* L² error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {X:Type*} [MeasurableSpace X] {ν:Measure X}

theorem l2_sq_ordinary (w:Lp ℝ 2 ν):‖w‖^2=∫x,(w x)^2 ∂ν:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,pow_two]

theorem nested_obstacle_l2 (U:Set X) (meas:MeasurableSet U) (χ:X→ℝ) (mc:Measurable χ)
    (bounds:∀x,χ x∈Icc 0 1) (out:∀x∉U,χ x=1) (u:Lp ℝ 2 ν)
    (zero:∀ᵐx ∂ν,x∈U→u x=0) (f:X→ℝ) (hf:MemLp f 2 ν):
    ∃hg:MemLp (χ*f) 2 ν,‖hg.toLp _-u‖≤‖hf.toLp f-u‖ ∧
      (∫x in U,(f x)^2 ∂ν)≤‖hf.toLp f-u‖^2 := by
  have pn (x:X):‖χ x*f x‖≤‖f x‖:=by
    rw [norm_mul,Real.norm_of_nonneg (bounds x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (bounds x).2
  have hg:MemLp (χ*f) 2 ν:=hf.of_le (mc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall pn)
  refine ⟨hg,?_,?_⟩
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (hg.toLp _) u,Lp.coeFn_sub (hf.toLp _) u,
      hg.coeFn_toLp,hf.coeFn_toLp,zero] with x hs ht hx hy uz
    rw [hs,ht]
    change ‖hg.toLp _ x-u x‖≤‖hf.toLp f x-u x‖
    rw [hx,hy]
    change ‖χ x*f x-u x‖≤‖f x-u x‖
    by_cases h:x∈U
    · simpa only [uz h,sub_zero] using pn x
    · rw [out x h,one_mul]
  · have eq:∀ᵐx ∂ν.restrict U,(f x)^2=((hf.toLp f-u) x)^2:=by
      filter_upwards [ae_restrict_mem meas,ae_restrict_of_ae (μ:=ν) zero,
        ae_restrict_of_ae (μ:=ν) hf.coeFn_toLp,
        ae_restrict_of_ae (μ:=ν) (Lp.coeFn_sub (hf.toLp f) u)] with x xi uz hf' sx
      rw [sx]
      change (f x)^2=(hf.toLp f x-u x)^2
      rw [hf',uz xi,sub_zero]
    rw [integral_congr_ae eq,l2_sq_ordinary]
    exact setIntegral_le_integral (Lp.memLp (hf.toLp f-u)).integrable_sq
      (Eventually.of_forall (fun _=>sq_nonneg _))

#print axioms nested_obstacle_l2
end KiwiLean.S0003
