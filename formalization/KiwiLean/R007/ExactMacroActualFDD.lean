import KiwiLean.R007.ExactMacroJointFDD
import KiwiLean.R007.ExactMacroPhysicalCovariance
import KiwiLean.R007.EarlyWingCoupling
/-! Genuine joint Gaussian weak convergence of the late Gibbs wing at
arbitrary moving endpoints away from zero. The only specification of
the covariance is its ordinary deterministic continuum integral. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped Topology RealInnerProductSpace Matrix Interval

def loadRow {j w:ℕ}(M:ℝ)(L:ℕ)(F:ℝ→EuclideanSpace ℝ (Fin j)):Fin w→EuclideanSpace ℝ (Fin j):=
  fun i=>(1/sqrt M) • F (knot M L (i.val+1))

theorem physical_late_fdd {j:ℕ}{a b:ℝ}(ap:0<a)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w:ℕ→ℕ)(left:Tendsto (fun n=>knot (M n) (L n) 0) atTop (𝓝 a))
    (right:Tendsto (fun n=>knot (M n) (L n) (w n)) atTop (𝓝 b))(ab:a≤b)
    (F:ℝ→EuclideanSpace ℝ (Fin j))(fc:Continuous F)(C:ℝ)(cp:0≤C)
    (bound:∀x∈Icc (0:ℝ) (b+1),‖F x‖≤C)
    (S:Matrix (Fin j) (Fin j) ℝ)(ps:S.PosSemidef)
    (gram:∀t:EuclideanSpace ℝ (Fin j), (∫x in a..b,⟪F x,t⟫^2*wingDensity x)=t ⬝ᵥ S *ᵥ t):
    TendstoInDistribution (fun n=>vectorRecord (@rawRates (w n) (M n) (P n) (L n)) (loadRow (M n) (L n) F))
      atTop id (fun n=>blockLaw (@rawRates (w n) (M n) (P n) (L n))) (multivariateGaussian 0 S):=by
  let c:=a/2
  have cz:0<c:=half_pos ap
  have D:0<1-exp (-c):=sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr cz))
  have mon(n):Monotone (knot (M n) (L n)):=by
    intro i k ik;unfold knot;apply div_le_div_of_nonneg_right _ (P n).le
    have I:(i:ℝ)≤(k:ℝ):=by exact_mod_cast ik
    linarith only[I]
  have low:∀ᶠ n in atTop,c≤knot (M n) (L n) 0:=left.eventually (Ici_mem_nhds (half_lt_self ap))
  have high:∀ᶠ n in atTop,knot (M n) (L n) (w n)≤b+1:=right.eventually (Iic_mem_nhds (lt_add_one b))
  apply terminal_joint_weak_limit _ _ S ps (fun n=>C/sqrt (M n)) D
  · filter_upwards [low] with n hn;intro i
    rw [rawRates,boltzmann_success_as_exp]
    change 1-exp (-c)≤1-exp (-((((L n+i.val:ℕ):ℝ)+1)/(M n)))
    apply sub_le_sub_left;apply exp_le_exp.mpr;apply neg_le_neg
    have K:=hn.trans (mon n (Nat.zero_le (i.val+1)))
    unfold knot at K;push_cast at K ⊢;simpa only[add_assoc] using K
  · intro n;exact div_nonneg cp (sqrt_nonneg _)
  · filter_upwards [high] with n hn;intro i
    have K:=bound (knot (M n) (L n) (i.val+1))
      ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (P n).le,
       (mon n (Nat.succ_le_of_lt i.isLt)).trans hn⟩
    rw [loadRow,norm_smul,Real.norm_of_nonneg (by positivity:0≤1/sqrt (M n))]
    simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left K (by positivity:0≤1/sqrt (M n))
  · exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp large)
  · filter_upwards [high] with n hn
    have W:(w n:ℝ)/M n≤b+1:=by
      refine le_trans ?_ hn;unfold knot;apply div_le_div_of_nonneg_right _ (P n).le
      linarith only[(Nat.cast_nonneg (L n):0≤(L n:ℝ))]
    convert mul_le_mul_of_nonneg_right W (sq_nonneg C) using 1
    rw [div_pow,sq_sqrt (P n).le];ring
  · intro t
    have H:=physical_covariance_limit ap M P large L w left right ab (fun x=>⟪F x,t⟫) (fc.inner continuous_const)
    rw [gram t] at H
    convert H using 2;rename_i n
    congr 1;funext i;rw [loadRow,real_inner_smul_left,scalarRecord];ring

#print axioms physical_late_fdd
end KiwiLean.R007.BlockFourier.MacroBridge

