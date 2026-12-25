import KiwiLean.R007.ExactFourWingRegression
import Mathlib.Analysis.Normed.Order.Lattice
/-! BV in expectation over ANY finite sorted cut grid, uniformly in
its cardinality. The Gaussian field need not have independent time
increments. The deterministic min kernel is Lipschitz as a Hilbert
load, and taking out the two area directions only decreases its norm. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
def trueCutWing {a b:ℝ}(p:0<a)(h:a≤b)(t:ℝ):Wing a b:=
  wing p h (fun y=>min t y) (continuous_const.inf continuous_id)
def flatWing {a b:ℝ}(p:0<a)(h:a≤b):Wing a b:=wing p h (fun _=>1) continuous_const

theorem true_cut_lipschitz {a b:ℝ}(p:0<a)(h:a≤b)(t s:ℝ):
    ‖trueCutWing p h t-trueCutWing p h s‖≤|t-s| * ‖flatWing p h‖:=by
  apply Lp.norm_le_mul_norm_of_ae_le_mul (f:=trueCutWing p h t-trueCutWing p h s) (g:=flatWing p h) (c:=|t-s|)
  filter_upwards [Lp.coeFn_sub (trueCutWing p h t) (trueCutWing p h s),
    (wing_mem p h (fun y=>min t y) (continuous_const.inf continuous_id)).coeFn_toLp,
    (wing_mem p h (fun y=>min s y) (continuous_const.inf continuous_id)).coeFn_toLp,
    (wing_mem p h (fun _=>1) continuous_const).coeFn_toLp] with y A B C D
  change trueCutWing p h t y=cellFunction a _ y at B
  change trueCutWing p h s y=cellFunction a _ y at C
  change flatWing p h y=cellFunction a _ y at D
  rw [A];change ‖trueCutWing p h t y-trueCutWing p h s y‖≤|t-s| * ‖flatWing p h y‖
  rw[B,C,D];simp only [cellFunction,one_mul,Real.norm_eq_abs,←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_inf_sub_inf_le_abs t s y) (abs_nonneg _)

theorem charge_projection_nonexpansive {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (g:Bool→E)(x:E):‖removeCharges g x‖≤‖x‖:=by
  have P(v u:E):‖Macro.residual v u‖≤‖v‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [residual_norm_identity];exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (P _ _).trans (P _ _)


#print axioms true_cut_lipschitz
#print axioms charge_projection_nonexpansive
end KiwiLean.R007.BlockFourier.MacroBridge
