import KiwiLean.R007.ExactPinnedCurveLoad
import KiwiLean.R007.ExactLatePinnedSupport
/-! Sorted-grid variation of BOTH true oriented min-kernel loads and
their two-area conditional means, uniformly over the mesh cardinality. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal RealInnerProductSpace
def signedWing {a b:ℝ}(side:Bool)(x:Wing a b):FourWing a b:=if side then wingCol x else wingRow x
theorem oriented_difference_size {a b:ℝ}(side:Bool)(x y:Wing a b):
    ‖signedWing side x-signedWing side y‖^2=2*‖x-y‖^2:=by
  have E:signedWing side x-signedWing side y=signedWing side (x-y):=by
    cases side <;> apply (WithLp.ext_iff 2).mpr <;> funext i <;> fin_cases i <;> simp [signedWing,wingRow,wingCol] <;> abel
  rw [E]
  cases side <;> simp only [←real_inner_self_eq_norm_sq,PiLp.inner_apply] <;> simp [signedWing,wingRow,wingCol,Fin.sum_univ_succ,two_mul] <;> exact norm_sub_rev _ _
theorem oriented_affine_lipschitz {a b:ℝ}(p:0<a)(h:a≤b)(s:Bool)(t u:ℝ):
    ‖signedWing s (trueCutWing p h t)-signedWing s (trueCutWing p h u)‖≤(2*‖flatWing p h‖)*|t-u|:=by
  have E:=oriented_difference_size s (trueCutWing p h t) (trueCutWing p h u)
  have L:=true_cut_lipschitz p h t u
  have P:0≤|t-u| *‖flatWing p h‖:=mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have Q:=mul_self_le_mul_self (norm_nonneg _) L
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [E]
  nlinarith only [Q,sq_nonneg (|t-u| *‖flatWing p h‖)]
theorem coefficient_abs_cap {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E] (x u:E):
    |Macro.coefficient x u|≤‖x‖/‖u‖:=by
  by_cases h:u=0
  · simp [Macro.coefficient,h]
  · have H:=norm_pos_iff.mpr h
    rw [Macro.coefficient,abs_div,abs_of_pos (sq_pos_of_pos H)]
    apply (div_le_div_iff₀ (sq_pos_of_pos H) H).mpr
    have I:=abs_real_inner_le_norm x u
    calc |⟪x,u⟫| *‖u‖≤(‖x‖*‖u‖)*‖u‖:=mul_le_mul_of_nonneg_right I H.le
         _=‖x‖*‖u‖^2:=by ring
theorem two_charge_shift_cap {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (g:Bool→E)(t:Bool→ℝ)(x:E):
    |pinShift g t x|≤‖x‖*(|t false|/‖g false‖+|t true|/‖g true‖):=by
  unfold pinShift
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  calc _≤(‖x‖/‖g false‖)*|t false|+(‖x‖/‖g true‖)*|t true|:=
          add_le_add (mul_le_mul_of_nonneg_right (coefficient_abs_cap _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (coefficient_abs_cap _ _) (abs_nonneg _))
       _=_:=by ring
#print axioms oriented_affine_lipschitz
#print axioms two_charge_shift_cap
end KiwiLean.R007.BlockFourier.MacroBridge

