import KiwiLean.S0003.BallPolarObstacle
import KiwiLean.S0003.BallShellTangent
/-! Sharp lower first variation for the genuine finite chart. Bernoulli's
inequality is tangent at the unit ball: no unproved material derivative or
Taylor remainder is needed on the lower side. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_star_collar_tangent (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x)
    (dc:Continuous D) (R f:sphere (0:H) 1→ℝ) (rc:Continuous R) (fc:Continuous f)
    {B L ε δ err:ℝ} (pos:∀θ,0<R θ) (bound:∀θ,R θ≤B) (bl:B≤L) (lp:0<L) (ep:0<ε) (e1:ε≤1)
    (lower:∀θ,1+δ*f θ-err≤R θ) (dom:∀θ:sphere (0:H) 1,1≤F (R θ • θ.val)):
    (β:ℝ)*(1-ε)*(μ.toSphere.real univ+(β:ℝ)*δ*(∫θ,f θ ∂μ.toSphere)-(β:ℝ)*err*μ.toSphere.real univ) ≤
      ballDirichlet μ D 0 (2*L) +
      ((β:ℝ)*B^β/ε/L^(β+2))*(∫x in closedBall (0:H) (2*L),(F x)^2 ∂μ) :=by
  have fi:Integrable f μ.toSphere:=integrableOn_univ.mp
    (fc.continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ)
  have zc:Continuous (fun θ:sphere (0:H) 1=>(R θ)^β):=by fun_prop
  have ri:Integrable (fun θ=>(R θ)^β) μ.toSphere:=integrableOn_univ.mp
    (zc.continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ)
  exact (mul_le_mul_of_nonneg_left (integrated_shell_tangent μ.toSphere β R f (fun θ=>(pos θ).le) lower ri fi)
    (mul_nonneg (Nat.cast_nonneg β) (sub_nonneg.mpr e1))).trans
      (actual_star_collar_lower μ β bp dim F D hd dc R rc pos bound bl lp ep e1 dom)

#print axioms actual_star_collar_tangent
end KiwiLean.S0003
