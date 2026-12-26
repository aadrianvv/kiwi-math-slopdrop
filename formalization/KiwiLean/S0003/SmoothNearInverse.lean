import KiwiLean.S0003.RiemannianCoreLipschitz
import KiwiLean.S0003.GenuineRebasedCurve
/-! Genuine tangent-to-path distortion with no minimizing-geodesic
hypothesis: an inverse coordinate map is only controlled on the larger
physical ball, and competing paths are allowed to leave the chart. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Bundle Set Metric MeasureTheory Manifold
open scoped Bundle ENNReal NNReal Manifold ContDiff
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace
variable {E H M V:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I:ModelWithCorners ℝ E H} [PseudoMetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x:M)=>TangentSpace I x)] [IsRiemannianManifold I M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem path_ratio_of_two_distances {a b δ:ℝ} (ap:0<a) (bn:0≤b) (δn:0≤δ)
    (out:b≤(1+δ)*a) (back:a≤(1+δ)*b):
    0<b ∧ |a/b-1|≤δ:=by
  have bp:0<b:=lt_of_le_of_ne bn (by
    intro z
    subst b
    exact (not_le.mpr ap) (by simpa using back))
  refine ⟨bp,abs_le.mpr ⟨?_,?_⟩⟩
  · rw [le_sub_iff_add_le,le_div_iff₀ bp]
    by_cases h:a≤b
    · nlinarith [mul_le_mul_of_nonneg_left h δn]
    · nlinarith [mul_nonneg δn bp.le]
  · rw [sub_le_iff_le_add,div_le_iff₀ bp]
    simpa only [add_comm δ 1] using back

set_option backward.isDefEq.respectTransparency false in
theorem true_two_smooth_map_path_ratio (p:M) (φ:V→M) (ψ:M→V) {r:ℝ} (rp:0<r)
    {δ:ℝ≥0} (δ1:δ≤1) (origin:φ 0=p)
    (inv:∀v∈ball (0:V) r,ψ (φ v)=v)
    (sm1:∀v∈ball (0:V) r,ContMDiffAt 𝓘(ℝ,V) I 1 φ v)
    (d1:∀v∈ball (0:V) r,‖mfderiv 𝓘(ℝ,V) I φ v‖ₑ≤((1+δ:ℝ≥0):ℝ≥0∞))
    (sm2:∀q∈ball p (8*r),ContMDiffAt I 𝓘(ℝ,V) 1 ψ q)
    (d2:∀q∈ball p (8*r),‖mfderiv I 𝓘(ℝ,V) ψ q‖ₑ≤((1+δ:ℝ≥0):ℝ≥0∞)) :
    ∀v∈ball (0:V) r,∀w∈ball (0:V) r,v≠w→
      0<dist (φ v) (φ w) ∧ |dist v w/dist (φ v) (φ w)-1|≤(δ:ℝ):=by
  have f:=actual_smooth_param_lipschitz (I:=I) φ (convex_ball (0:V) r) sm1 d1
  have k0:0<(1+δ:ℝ≥0):=by positivity
  have phys (v:V) (hv:v∈ball (0:V) r):φ v∈ball p (2*r):=by
    rw [←origin,mem_ball]
    have h:=f.dist_le_mul v hv 0 (mem_ball_self rp)
    have δr:(δ:ℝ)≤1:=by exact_mod_cast δ1
    have δb:(1:ℝ)+(δ:ℝ)≤2:=by linarith only [δr]
    exact h.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_left (mem_ball.mp hv) (show (0:ℝ)<(1+δ:ℝ≥0) by exact_mod_cast k0))
      (mul_le_mul_of_nonneg_right δb rp.le))
  have er:4*(2*r)=8*r:=by ring
  have g:=true_chart_reverse_lipschitz (I:=I) p ψ (show 0<2*r by positivity) k0
    (by simpa only [er] using sm2) (by simpa only [er] using d2)
  intro v hv w hw ne
  have h:=g.dist_le_mul _ (phys v hv) _ (phys w hw)
  rw [inv v hv,inv w hw] at h
  exact path_ratio_of_two_distances (dist_pos.mpr ne) (dist_nonneg ..) δ.coe_nonneg
    (f.dist_le_mul v hv w hw) h

#print axioms true_two_smooth_map_path_ratio
end KiwiLean.S0003
