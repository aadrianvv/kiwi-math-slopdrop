import KiwiLean.R007.ActualExitStencilEnergy
import KiwiLean.R007.OrdinaryExitCapEnergy

/-! Place the physical exit sums and the fixed continuum observations
on one white sheet. The original integer cells are kept whole, including
the final cell, with the same left cutoff as the finite energy bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.Switch.Low
open scoped ENNReal Topology

theorem integer_exit_meas (N : ℕ) (ε : ℝ) (w : ℕ → ℝ) :
    Measurable (integerExitSeed N ε w) :=
  Finset.measurable_fun_sum _ fun i _ => (exitCell_meas _ i).const_mul _

theorem integer_exit_mem (N : ℕ) (ε : ℝ) (w : ℕ → ℝ) :
    MemLp (integerExitSeed N ε w) 2 volume :=
  memLp_finsetSum _ fun i _ => (exitCell_mem _ i).const_mul _

theorem retained_exit_bounds {N i : ℕ} {ε : ℝ} (hi : i ∈ exitRetainedIndices N ε) :
    ε * N ≤ i ∧ i < N :=
  ⟨Nat.ceil_le.mp (mem_Ico.mp hi).1,(mem_Ico.mp hi).2⟩

theorem integer_exit_outside (N : ℕ) (ε : ℝ) (w : ℕ → ℝ) (v : ℝ) (hv : v ∉ Ioc ε 1) :
    integerExitSeed N ε w v = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨lo,lt⟩ := retained_exit_bounds hi
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt lt
  have hi' : ((i : ℝ)+1) / N ≤ 1 := (div_le_one np).mpr (by exact_mod_cast lt)
  have out : v ∉ exitCellI N i :=
    fun p => hv ⟨((le_div_iff₀ np).mpr lo).trans_lt p.1,p.2.trans hi'⟩
  rw [exitCellRaw,indicator_of_notMem out,mul_zero]

theorem integer_exit_white (N : ℕ) (ε : ℝ) (w : ℕ → ℝ) :
    macroWhite (integer_exit_meas N ε w) (integer_exit_mem N ε w) =
      ∑ i ∈ exitRetainedIndices N ε, w i • unitExitCell N i := by
  have row (i : ℕ) : ⇑(w i • unitExitCell N i) =ᵐ[volume]
      fun x => w i * logPull (exitCellRaw N i) x := by
    have e : ⇑(unitExitCell N i) =ᵐ[volume] logPull (exitCellRaw N i) := MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_smul (w i) (unitExitCell N i), e] with x a b
    exact a.trans (congrArg (w i * ·) b)
  have f : ⇑(macroWhite (integer_exit_meas N ε w) (integer_exit_mem N ε w)) =ᵐ[volume]
      logPull (integerExitSeed N ε w) := MemLp.coeFn_toLp _
  apply Lp.ext
  filter_upwards [f,Lp.coeFn_finsetSum (exitRetainedIndices N ε) (fun i => w i • unitExitCell N i),
    ae_all_iff.mpr row] with x a b c
  rw [a,b,Finset.sum_apply,logPull,integerExitSeed,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [c i,logPull]
  ring

def exitLimitRaw (reserve : Bool) (ε θ x : ℝ) : ℝ → ℝ :=
  (Ioc ε 1).indicator (exitKernel reserve θ x)

theorem exitLimit_meas (reserve : Bool) (ε θ x : ℝ) : Measurable (exitLimitRaw reserve ε θ x) :=
  (measurable_exitKernel reserve θ x).indicator measurableSet_Ioc

theorem exitLimit_mem (reserve : Bool) (ε θ x : ℝ) : MemLp (exitLimitRaw reserve ε θ x) 2 volume := by
  have C := memLp_indicator_const (μ := volume) 2
    (measurableSet_Ioc (a := ε) (b := 1)).nullMeasurableSet (2 : ℝ)
    (Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  apply C.of_le (exitLimit_meas reserve ε θ x).aestronglyMeasurable
  filter_upwards with z
  by_cases h : z ∈ Ioc ε 1
  · have b := exitKernel_bound reserve θ x z
    rw [exitLimitRaw,indicator_of_mem h,indicator_of_mem h,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg b.1,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact b.2
  · rw [exitLimitRaw,indicator_of_notMem h,indicator_of_notMem h]

/-- Fixed observation in the cap coordinates, independent of the horizon. -/
def exitLimitLoad (reserve : Bool) (R ε θ x : ℝ) : Driving :=
  whiteShift R (macroWhite (exitLimit_meas reserve ε θ x) (exitLimit_mem reserve ε θ x))

theorem exitLimit_supported (reserve : Bool) {R ε : ℝ} (cut : exp (-R) ≤ ε) (θ x : ℝ) :
    sheetSupported (Ioc 0 R) (exitLimitLoad reserve R ε θ x) := by
  apply compact_exit_cap_supported (exitLimit_meas reserve ε θ x) (exitLimit_mem reserve ε θ x) R
  intro z out
  exact indicator_of_notMem (fun p => out ⟨cut.trans_lt p.1,p.2⟩) _

/-- Normalized sum on the original integer log cells. -/
def exitStencilLoad (N : ℕ) (ε : ℝ) (w : ℕ → ℝ) : Driving :=
  ∑ i ∈ exitRetainedIndices N ε, w i • ((1 / sqrt (N : ℝ)) • logCell i)

theorem exitStencil_as_translation {N : ℕ} (np : 0 < N) (R ε : ℝ) (w : ℕ → ℝ) :
    exitStencilLoad N ε w = whiteShift (log N - R)
      (whiteShift R (macroWhite (integer_exit_meas N ε w) (integer_exit_mem N ε w))) := by
  rw [integer_exit_white]
  exact normalized_stencil_exact (by exact_mod_cast np : 0 < (N : ℝ)) _ _ _

theorem exit_stencil_white_limit {ε x θ : ℝ} (ep : 0 < ε) (tp : 0 < θ) (reserve : Bool) (R : ℝ)
    {N : ℕ → ℕ} (nl : Tendsto N atTop atTop) {a β : ℕ → ℝ}
    (la : Tendsto a atTop (𝓝 θ)) (lb : Tendsto β atTop (𝓝 x)) :
    let w := fun n (i : ℕ) => exitKernel reserve (a n) (β n) (i / (N n : ℝ))
    Tendsto (fun n => ‖exitStencilLoad (N n) ε (w n) -
      whiteShift (log (N n) - R) (exitLimitLoad reserve R ε θ x)‖) atTop (𝓝 0) := by
  intro w
  have E := finite_stencil_energy ep tp reserve nl la lb
  have D := same_sheet_stencil_norm_limit (fun n => integer_exit_meas (N n) ε (w n))
    (exitLimit_meas reserve ε θ x) (fun n => integer_exit_mem (N n) ε (w n))
    (exitLimit_mem reserve ε θ x) R ep.le (fun n => integer_exit_outside (N n) ε (w n))
    (fun _ hz => indicator_of_notMem hz _) (by
      apply E.congr
      intro n
      apply setIntegral_congr_fun measurableSet_Ioc
      intro z hz
      simp only [exitLimitRaw,indicator_of_mem hz,w])
  apply D.congr'
  filter_upwards [nl.eventually_ge_atTop 1] with n pos
  rw [exitStencil_as_translation pos R,exitLimitLoad,← map_sub (whiteShift (log (N n) - R)),(whiteShift _).norm_map]

#print axioms integer_exit_white
#print axioms exitLimit_supported
#print axioms exit_stencil_white_limit
end KiwiLean.R007.Gaussian
