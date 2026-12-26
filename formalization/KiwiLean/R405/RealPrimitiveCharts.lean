import KiwiLean.R405.RamifiedHolomorphicDescent
import KiwiLean.R405.SchwarzAnalyticTrace

/-! # Reflection and forward maps in genuine reduced parameter coordinates
The target chart coordinate on the unreduced sheet is e. Source fibers are the
actual normalized power (u z)^b, including b>1 at a singularity. Agreement on
representatives suffices; no antiholomorphicity of the quotient map is assumed. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex
open scoped ComplexConjugate

theorem reflected_primitive_chart {u r e J : ℂ → ℂ} {b : ℕ} (hb : 0<b)
    (hu : AnalyticAt ℂ u 0) (hud : deriv u 0≠0) (hu0 : u 0=0)
    (hr : AnalyticAt ℂ (fun z => conj (r z)) 0) (he : AnalyticAt ℂ e (r 0))
    (hval : ∀ᶠ z in 𝓝 0, J ((u z)^b)=e (r z)) :
    AnalyticAt ℂ (fun w => conj (J w)) 0 := by
  apply antiholomorphic_of_ramified_read hb hu hud hu0
  have H := (analytic_mirror he).comp (f:=fun z => conj (r z)) hr
  apply H.congr
  filter_upwards [hval] with z hz
  simp [mirror,hz]

theorem forward_primitive_chart {u r e J : ℂ → ℂ} {b : ℕ} (hb : 0<b)
    (hu : AnalyticAt ℂ u 0) (hud : deriv u 0≠0) (hu0 : u 0=0)
    (hr : AnalyticAt ℂ r 0) (he : AnalyticAt ℂ e (r 0))
    (hval : ∀ᶠ z in 𝓝 0, J ((u z)^b)=e (r z)) :
    AnalyticAt ℂ J 0 := by
  apply analytic_of_ramified_read hb hu hud hu0
  exact (he.comp hr).congr (hval.mono fun _ eq => eq.symm)

#print axioms reflected_primitive_chart
#print axioms forward_primitive_chart
end KiwiLean.R405
