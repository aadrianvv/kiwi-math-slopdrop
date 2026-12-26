import KiwiLean.R033.SignedTerminalRead
import KiwiLean.R033.SignedLaplaceFresh

/-! A persistent margin on the negative end of the clock gives an inverse
frequency margin at the direct end. The opposite orientation is exponentially
small for every path in the Laplace family. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory unitInterval

def signedSide (b : Bool) (v : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  if b then terminalReflect 2 v else v

theorem signedSide_add (b : Bool) (u v : C(ℝ,ℝ)) :
    signedSide b (u+v) = signedSide b u + signedSide b v := by
  ext w
  cases b <;> simp [signedSide,terminalReflect,mul_add]

theorem signedSide_cont (b : Bool) : Continuous (signedSide b) := by
  cases b
  · exact continuous_id
  exact terminalReflect_cont.comp (continuous_const.prodMk continuous_id)

theorem signed_decay (D : ℝ) {a : ℝ} (ap : 0 < a) :
    Tendsto (fun w : ℝ => D*(1+w)^2*exp (-a*w)) atTop (𝓝 0) := by
  have E := fun s => tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s a ap
  have H := (((E 0).add ((E 1).const_mul 2)).add (E 2)).const_mul D
  simp only [rpow_zero,rpow_one,rpow_two,mul_zero,add_zero] at H
  exact H.congr fun w => by ring

theorem signed_reflected_decay {v : C(ℝ,ℝ)} (hv : v ∈ laplaceFamily) :
    ∀ᶠ w : ℝ in atTop, (1+w) * signedSide true v w ≤ 1/8 := by
  obtain ⟨n,A,B,ha,hb,rfl⟩ := mem_iUnion.mp hv
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (signed_decay n one_pos).eventually_le_const (by norm_num : (0:ℝ) < 1/8)] with w wp lim
  have kw : ‖laplaceKernel (-w)‖ ≤ exp w := by
    apply (ContinuousMap.norm_le _ (exp_pos w).le).mpr
    intro x
    rw [laplaceKernel_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _),neg_neg]
    exact exp_le_exp.mpr (mul_le_of_le_one_right wp x.2.2)
  have bd (X : LaplaceDual) (hx : ‖X‖ ≤ n) : |X (laplaceKernel (-w))| ≤ n * exp w := by
    rw [←Real.norm_eq_abs]
    exact (X.le_opNorm _).trans (mul_le_mul hx kw (norm_nonneg _) (by positivity))
  have top : laplaceRead A B (-w) ≤ n * (1+w) * exp w := by
    change A (laplaceKernel (-w)) + -w * B (laplaceKernel (-w)) ≤ _
    nlinarith only [(abs_le.mp (bd A ha)).2,
      mul_le_mul_of_nonneg_left (abs_le.mp (bd B hb)).1 wp]
  change (1+w)*(exp (-w*2) * laplaceRead A B (-w)) ≤ _
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left top (exp_pos _).le) (by positivity : 0 ≤ 1+w)).trans ?_
  have eq : exp (-1*w) = exp (-w*2) * exp w := by rw [←exp_add]; congr 1; ring
  rw [eq] at lim
  exact le_trans (le_of_eq (by ring)) lim

theorem signed_direct_margin {J D : ℝ} {y : C(ℝ,ℝ)} (hy : y ∈ laplaceDomain)
    (good : y ∈ localGoodPaths (reverseClock 0 1) 0 J D (fun _ => 0)) :
    ∀ᶠ w : ℝ in atTop, (1+w) * signedSide false (laplaceDecode y) w ≤ -1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (J - reverseClock 0 1)] with w wp hw
  have h := good.2.2 (-log w) (by linarith only [hw])
  have eq : y (-log w) = sqrt 2 * exp (log w / 2) * laplaceDecode y w := by
    calc y (-log w) = laplaceObserve (laplaceDecode y) (-log w) :=
            congrArg (fun u : C(ℝ,ℝ) => u (-log w)) (Eq.symm hy)
         _ = _ := by simp [laplaceObserve,exp_log wp]
  have E : w * exp ((-log w - reverseClock 0 1)/2) = sqrt 2 * exp (log w/2) := by
    calc _ = exp (log w + ((-log w - reverseClock 0 1)/2)) := by rw [exp_add,exp_log wp]
         _ = exp (log 2/2 + log w/2) := by simp only [reverseClock,Nat.cast_one]; ring_nf
         _ = _ := by rw [exp_add,exp_half,exp_log (by norm_num : (0:ℝ)<2)]
  rw [eq,zero_sub] at h
  have m := mul_le_mul_of_nonneg_left h wp.le
  rw [mul_neg,E] at m
  have B : w * laplaceDecode y w ≤ -1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < sqrt 2 * exp (log w/2))
    linarith only [m]
  have nonpos : laplaceDecode y w ≤ 0 := nonpos_of_mul_nonpos_right
    (B.trans (by norm_num)) wp
  change (1+w)*laplaceDecode y w ≤ -1
  linarith only [B,nonpos]

#print axioms signed_reflected_decay
#print axioms signed_direct_margin
end KiwiLean.R033
