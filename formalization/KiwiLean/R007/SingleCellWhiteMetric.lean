import KiwiLean.R007.SingleCellInterpolation
import KiwiLean.R007.PhysicalCellWhiteLaw
/-! Canonical Gaussian metric of the interpolation residual: after localization
to its single physical cell it is (2/k)-Lipschitz in the query threshold.
Together with the dyadic Gaussian guard this prices every point of the cell;
a bound at one predetermined point would not suffice for continuous killing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.R007.BlockFourier
open scoped ENNReal RealInnerProductSpace

theorem cell_defect_lip {k y:ℝ}(pk:0<k)(iy:y∈Ioc k (k+1))(u v:ℝ):
    |cellDefect k u y-cellDefect k v y|≤(2/k)*|u-v|:=by
  have py:=pk.trans iy.1
  have A:|kernelCut u y-kernelCut v y|≤|u-v|/y:=by
    have H:=abs_min_sub_min_le_max (1:ℝ) (u/y) 1 (v/y)
    simpa only [kernelCut,sub_self,abs_zero,←sub_div,abs_div,abs_of_pos py,max_eq_right (div_nonneg (abs_nonneg _) py.le)] using H
  have B:0≤1-k/y:=sub_nonneg.mpr ((div_le_one py).2 iy.1.le)
  have C:1-k/y≤1/y:=by
    apply sub_le_iff_le_add.mpr
    rw [←add_div]
    exact (one_le_div py).2 (by linarith [iy.2])
  have E:cellDefect k u y-cellDefect k v y=
       (kernelCut u y-kernelCut v y)-(u-v)*(1-k/y):=by
    simp only [cellDefect,kernelCut,min_eq_left ((one_le_div py).2 iy.2),
      min_eq_right ((div_le_one py).2 iy.1.le)]
    ring
  have yd:=one_div_le_one_div_of_le pk iy.1.le
  rw [E]
  calc _≤|kernelCut u y-kernelCut v y|+|(u-v)*(1-k/y)|:=abs_sub _ _
       _≤|u-v|/y+|u-v| * (1/y):=by
          rw [abs_mul,abs_of_nonneg B]
          exact add_le_add A (mul_le_mul_of_nonneg_left C (abs_nonneg _))
       _=2 * |u-v| * (1/y):=by ring
       _≤2 * |u-v| * (1/k):=mul_le_mul_of_nonneg_left yd (by positivity)
       _=_:=by ring

def rawDefect (k:ℕ)(u:ℝ):ℝ→ℝ:=(physicalCell k).indicator (cellDefect k u)
theorem rawDefect_meas (k:ℕ)(u:ℝ):Measurable (rawDefect k u):=by
  unfold rawDefect
  apply Measurable.indicator _ measurableSet_Ioc
  unfold cellDefect kernelCut
  fun_prop

theorem rawDefect_mem (k:ℕ)(pk:0<k)(u:ℝ):MemLp (rawDefect k u) 2 volume:=by
  have kp:0<(k:ℝ):=by exact_mod_cast pk
  let c:=(2/(k:ℝ))*|u-k|
  have fin:(volume:Measure ℝ) (physicalCell k)≠∞:=by rw [physicalCell,Real.volume_Ioc];exact ENNReal.ofReal_ne_top
  have H:=memLp_indicator_const (μ:=volume) 2 (measurableSet_Ioc (a:=(k:ℝ)) (b:=k+1)).nullMeasurableSet c (Or.inr fin)
  apply H.of_le (rawDefect_meas _ _).aestronglyMeasurable
  apply Eventually.of_forall;intro y
  change ‖(physicalCell k).indicator (cellDefect k u) y‖≤‖(physicalCell k).indicator (fun _=>c) y‖
  by_cases iy:y∈physicalCell k
  · have z:cellDefect k (k:ℝ) y=0:=by unfold cellDefect;ring
    have L:=cell_defect_lip kp iy u k
    rw [z,sub_zero] at L
    rw [indicator_of_mem iy,indicator_of_mem iy,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤c by dsimp [c];positivity)]
    exact L
  · simp only [indicator_of_notMem iy,le_refl]

def defectLoad (k:ℕ)(pk:0<k)(u:ℝ):Lp ℝ 2 (volume:Measure ℝ):=(rawDefect_mem k pk u).toLp _

theorem white_cell_lipschitz (k:ℕ)(pk:0<k)(u v:ℝ):
    ‖defectLoad k pk u-defectLoad k pk v‖≤(2/k)*|u-v|:=by
  let c:=(2/(k:ℝ))*|u-v|
  have nn:0≤c:=by dsimp [c];positivity
  have N:‖unitCellLoad k‖=1:=by
    have S:=unitCell_inner_eq k k
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at S
    nlinarith only [S,norm_nonneg (unitCellLoad k)]
  calc _≤‖c • unitCellLoad k‖:=by
          apply Lp.norm_le_norm_of_ae_le
          have uc:⇑(unitCellLoad k)=ᵐ[volume](physicalCell k).indicator (fun _=>1):=indicatorConstLp_coeFn
          filter_upwards [Lp.coeFn_sub (defectLoad k pk u) (defectLoad k pk v),Lp.coeFn_smul c (unitCellLoad k),
              (rawDefect_mem k pk u).coeFn_toLp,(rawDefect_mem k pk v).coeFn_toLp,uc] with y H U uu vv I
          change ‖(defectLoad k pk u-defectLoad k pk v) y‖≤‖(c • unitCellLoad k : Lp ℝ 2 (volume:Measure ℝ)) y‖
          rw [H,U,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,I]
          change ‖(rawDefect_mem k pk u).toLp _ y-(rawDefect_mem k pk v).toLp _ y‖≤_
          rw [uu,vv]
          by_cases iy:y∈physicalCell k
          · simp only [rawDefect,indicator_of_mem iy,mul_one,Real.norm_eq_abs,abs_of_nonneg nn]
            exact cell_defect_lip (by exact_mod_cast pk) iy u v
          · simp [rawDefect,iy]
       _=_:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg nn,N,mul_one]
#print axioms white_cell_lipschitz
end KiwiLean.R007.BlockApprox
