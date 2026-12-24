import KiwiLean.R007.LowDyadicUpper
import KiwiLean.R007.WhiteLoads

/-! # Physical unit cells in logarithmic white noise

The change of variables y = exp x sends each physical cell to an
orthonormal vector. At time log k the exact cusp load dominates each
right-endpoint cut weight on its own cell.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Gaussian
open scoped ENNReal Classical Topology RealInnerProductSpace

def cellFun (i : ℕ) (x : ℝ) :=
  if exp x ∈ Set.Ioc (i:ℝ) (i+1) then exp (x/2) else 0

private theorem cell_mass (i : ℕ) : (∫ x, cellFun i x ^ 2) = 1 := by
  let S := Set.Ioc (i:ℝ) (i+1)
  have he (x : ℝ) : cellFun i x^2 = exp x • (S.indicator (fun _ => (1:ℝ)) (exp x)) := by
    by_cases h : exp x ∈ S
    · rw [cellFun,ite_eq_left h,Set.indicator_of_mem h,smul_eq_mul,mul_one,sq,← exp_add]
      ring_nf
    rw [cellFun,ite_eq_right h,Set.indicator_of_notMem h]
    simp
  simp_rw [he]
  have hs : S ⊆ Set.Ioi (0:ℝ) := fun _ h => lt_of_le_of_lt (by positivity) h.1
  rw [integral_comp_exp,setIntegral_indicator (measurableSet_Ioc),Set.inter_eq_right.mpr hs,
    setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le (by linarith)]
  ring

private theorem cell_mem (i : ℕ) : MemLp (cellFun i) 2 volume := by
  have hm : Measurable (cellFun i) :=
    Measurable.ite (measurableSet_Ioc.preimage Real.measurable_exp)
      (by fun_prop) measurable_const
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact Integrable.of_integral_ne_zero ((cell_mass i).trans_ne one_ne_zero)

def logCell (i : ℕ) : Driving := (cell_mem i).toLp _
theorem logCell_ae (i : ℕ) : ⇑(logCell i) =ᵐ[volume] cellFun i := MemLp.coeFn_toLp _

theorem logCell_inner (i j : ℕ) :
    ⟪logCell i,logCell j⟫ = (if i=j then (1:ℝ) else 0) := by
  rw [L2.inner_def]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,← cell_mass i]
    apply integral_congr_ae
    filter_upwards [logCell_ae i] with x hx
    rw [hx,Real.inner_apply,sq]
  rw [ite_eq_right h]
  apply integral_eq_zero_of_ae
  filter_upwards [logCell_ae i,logCell_ae j] with x hi hj
  rw [hi,hj,Real.inner_apply,cellFun,cellFun]
  split_ifs with hj' hi' <;> try simp
  rcases hj' with ⟨hl,hr⟩
  rcases hi' with ⟨hl',hr'⟩
  rcases lt_or_gt_of_ne h with h|h
  · linarith [show (i:ℝ)+1 ≤ j by exact_mod_cast h]
  linarith [show (j:ℝ)+1 ≤ i by exact_mod_cast h]

private theorem cap_cusp {k : ℝ} (hk : 0 < k) (x : ℝ) :
    √2 * √k * cusp (x - log k) = min 1 (k/exp x) * exp (x/2) := by
  have he : √k = exp (log k/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hk]; congr 1; ring
  rw [cusp,he]
  rcases le_total x (log k) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left ((one_le_div (exp_pos x)).mpr
      ((le_log_iff_exp_le hk).mp h)),one_mul]
    rw [neg_neg,mul_assoc,mul_div_assoc',← exp_add,show log k/2 + (x-log k)/2 = x/2 by ring]
    field_simp
  rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right ((div_le_one (exp_pos x)).mpr
    ((log_le_iff_le_exp hk).mp h))]
  rw [mul_assoc,mul_div_assoc',← exp_add,show log k/2 + -(x-log k)/2 = log k + x/2 - x by ring,
    Real.exp_sub,Real.exp_add,Real.exp_log hk]
  field_simp

def capLoad (k : ℕ) := (√2 * √(k:ℝ)) • load (log k)

theorem capLoad_inner (k : ℕ) (hk : 0 < k) (i : ℕ) :
    cutW k i ≤ ⟪capLoad k,logCell i⟫ := by
  have he : ⟪logCell i,logCell i⟫ = (1:ℝ) := by rw [logCell_inner,ite_eq_left rfl]
  rw [← mul_one (cutW k i),← he,capLoad,real_inner_smul_left,L2.inner_def,L2.inner_def,
    ← integral_const_mul,← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner _ _).const_mul _) ((L2.integrable_inner _ _).const_mul _)
  filter_upwards [load_ae (log k),logCell_ae i] with x hh hi
  rw [hh,hi,Real.inner_apply,Real.inner_apply,cellFun]
  split_ifs with hx
  · have hl : cutW k i ≤ min 1 ((k:ℝ)/exp x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (exp_pos _) hx.2)
    rw [← mul_assoc _ (cusp _),cap_cusp (by positivity : 0 < (k:ℝ)),mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  simp

#print axioms logCell_inner
#print axioms capLoad_inner
end KiwiLean.R007.Switch.Low
