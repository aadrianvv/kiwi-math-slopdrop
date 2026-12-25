import KiwiLean.R007.ExactGaussianContractionGrid
import KiwiLean.R007.ExactPinnedCurveLoad
import KiwiLean.R007.ExactLinearWingOutput
/-! Mesh-independent probability bound for Gaussian *residual* curves.
It remains valid after both area directions and the common positive
Gaussian direction have all been projected out. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal Topology RealInnerProductSpace
variable {Ω E:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    [NormedAddCommGroup E][InnerProductSpace ℝ E]
def postMap (g:Bool→E)(e:E):E→ₗ[ℝ]E:=(resMap e).comp (pinnedMap g)
theorem post_norm (g:Bool→E)(e u:E):‖postMap g e u‖≤‖u‖:=by
  have H(v:E):‖Macro.residual v e‖≤‖v‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [residual_norm_identity];exact sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (H (removeCharges g u)).trans (charge_projection_nonexpansive g u)

theorem true_projected_grid_escape (J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(g:Bool→E)(e:E)
    (F:ℕ→E)(N:ℕ)(t:ℕ→ℝ)(B:ℝ)(lip:∀i<N,‖F (i+1)-F i‖≤B*(t (i+1)-t i))
    {R:ℝ}(rp:0<R):
    P.real {w|∃i:ℕ,i≤N ∧ R≤|J (postMap g e (F i)) w|}≤(‖F 0‖+B*(t N-t 0))/R:=
  contraction_grid_escape J (postMap g e) (post_norm g e) F N t B lip rp
#print axioms true_projected_grid_escape
end KiwiLean.R007.BlockFourier.MacroBridge
