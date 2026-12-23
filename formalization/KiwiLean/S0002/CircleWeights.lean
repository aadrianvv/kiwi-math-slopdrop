import KiwiLean.S0002.PhysicalCoefficients
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Uniform bounds for the actual co-moving linear weights. The cancellation
U−V−R′ = Df(e)e − D²f(g)[e,e] eliminates every dependence on derivatives
of a chosen frame; compactness is taken on two fixed unit spheres. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Metric MeasureTheory Spectral
open scoped InnerProductSpace Interval
private abbrev F := fEuclidean
private abbrev L := fderiv ℝ F
private abbrev H := fderiv ℝ L
private theorem ls : ContDiff ℝ 1 L := (fEuclidean_smooth 2).fderiv_right (by decide)
private theorem hs : Continuous H := ls.continuous_fderiv (by decide)

theorem Triple.weight_deriv (T : Triple) (t : ℝ) :
    deriv T.R t=H (T.eVel t) (T.ePos t) (T.ePos t)-T.V t := by
  have J := (ls.differentiable (by decide) (T.eVel t)).hasFDerivAt.comp_hasDerivAt t (deriv_velocity T.e T.g t)
  have P := (J.clm_apply (deriv_point T.e T.g t)).neg.deriv
  change deriv T.R t= -((H (T.eVel t) (-(T.ePos t))) (T.ePos t)+L (T.eVel t) (T.eVel t)) at P
  rw [P,map_neg,ContinuousLinearMap.neg_apply];unfold Triple.V;ring

theorem uniform_projected_weights : ∃ B : ℝ,0≤B ∧ ∀T : Triple,∀t : ℝ,
    |T.U t-T.V t-deriv T.R t|≤B ∧ |T.V t+T.D t|≤B := by
  let K := sphere (0:E) 1 ×ˢ sphere (0:E) 1
  let U (p : E×E) := L p.1 p.1-H p.2 p.1 p.1
  let V (p : E×E) := L p.2 p.2+(F p.1-F p.2)
  have hu : Continuous U := ((ls.continuous.comp continuous_fst).clm_apply continuous_fst).sub
    ((((hs.comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst))
  have hv : Continuous V := ((ls.continuous.comp continuous_snd).clm_apply continuous_snd).add
    (((fEuclidean_smooth 1).continuous.comp continuous_fst).sub ((fEuclidean_smooth 1).continuous.comp continuous_snd))
  have ck : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  obtain ⟨A,aa⟩ := ck.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨B,bb⟩ := ck.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨|A|+|B|,by positivity,?_⟩
  intro T t
  obtain ⟨E0,G0⟩ := orbit_unit _ _ T.e_unit T.g_unit T.eg t
  have hp : (T.ePos t,T.eVel t)∈K := ⟨by simpa [mem_sphere,dist_zero_right,Triple.ePos] using E0,
    by simpa [mem_sphere,dist_zero_right,Triple.eVel] using G0⟩
  have au : |U (T.ePos t,T.eVel t)|≤A := aa _ hp
  have bv : |V (T.ePos t,T.eVel t)|≤B := bb _ hp
  refine ⟨?_,bv.trans (by linarith [le_abs_self B,abs_nonneg A])⟩
  rw [T.weight_deriv,sub_sub_sub_cancel_right]
  exact au.trans (by linarith [le_abs_self A,abs_nonneg B])

theorem Triple.weights_regular (T : Triple) : Continuous T.U ∧ Continuous T.V ∧ Continuous T.A ∧
    ContDiff ℝ 1 T.D ∧ ContDiff ℝ 1 T.R ∧ ContDiff ℝ 1 T.S := by
  have pe : ContDiff ℝ 1 T.ePos := by unfold Triple.ePos orbitPoint;fun_prop
  have pg : ContDiff ℝ 1 T.eVel := by unfold Triple.eVel orbitVelocity;fun_prop
  have a : T.A=fun t ↦ L (T.ePos t) T.n := funext (actualA_point T.e T.g T.n)
  have s : T.S=fun t ↦ L (T.eVel t) T.n := by funext t;dsimp [Triple.S];rw [a];simp [Triple.ePos,Triple.eVel]
  refine ⟨((ls.comp pe).clm_apply pe).continuous,((ls.comp pg).clm_apply pg).continuous,?_,
    ((fEuclidean_smooth 1).comp pe).sub ((fEuclidean_smooth 1).comp pg),((ls.comp pg).clm_apply pe).neg,?_⟩
  · rw [a];exact ((ls.comp pe).clm_apply contDiff_const).continuous
  · rw [s];exact (ls.comp pg).clm_apply contDiff_const

theorem Triple.weights_period (T : Triple) : T.D period=T.D 0 ∧ T.R period=T.R 0 ∧ T.S period=T.S 0 := by
  have s (t : ℝ) : T.S t=L (T.eVel t) T.n := by dsimp [Triple.S,Triple.A];rw [actualA_point,shift_point];rfl
  simp [s,Triple.D,Triple.R,Triple.ePos,Triple.eVel,orbitPoint,orbitVelocity,period]

#print axioms Triple.weight_deriv
#print axioms uniform_projected_weights
#print axioms Triple.weights_regular
end
end KiwiLean.S0002.PhysicalFourier
