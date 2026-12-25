import KiwiLean.R007.ExactPhysicalMarkedArea
/-! Final two-area marked Fourier inversion on genuinely independent
partitions. Each pair of wings may have a different terminal width,
a different demanded lattice bin and two different path observables. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology Interval

structure AreaMarkSequence (M:ℕ→ℝ)(P:∀k,0<M k) where
  a:ℝ
  b:ℝ
  ap:0<a
  ab:a<b
  L:ℕ→ℕ
  w:ℕ→ℕ
  n:ℕ→ℕ
  ξ:ℝ
  left:Tendsto (fun k=>knot (M k) (L k) 0) atTop (𝓝 a)
  right:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 b)
  target:Tendsto (fun k=>(2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-(n k:ℝ))/(M k*sqrt (M k))) atTop (𝓝 ξ)

namespace AreaMarkSequence
variable {M:ℕ→ℝ}{P:∀k,0<M k}
abbrev Space (h:AreaMarkSequence M P)(k:ℕ):= (Fin (h.w k)→ℕ)×(Fin (h.w k)→ℕ)
def law (h:AreaMarkSequence M P)(k:ℕ):Measure (h.Space k):=wingPairLaw (rawRates (M k) (P k) (h.L k))
def pin (h:AreaMarkSequence M P)(k:ℕ):Set (h.Space k):={z|combinedArea (h.L k+1) z=h.n k}
def test (h:AreaMarkSequence M P)(f g:ℝ→ℝ)(k:ℕ):h.Space k→ℂ:=
   combinedMark (rawRates (M k) (P k) (h.L k)) (scalarRecord (M k) (h.L k) f) (scalarRecord (M k) (h.L k) g)
def limit (h:AreaMarkSequence M P)(f g:ℝ→ℝ):ℂ:=
   markedSlice (areaCoeff h.a h.b) (crossCoeff h.a h.b f g) (markCoeff h.a h.b f g) h.ξ/((2*Real.pi:ℝ):ℂ)
instance (h:AreaMarkSequence M P)(k:ℕ):IsProbabilityMeasure (h.law k):=by unfold law;infer_instance

theorem marked (h:AreaMarkSequence M P)(large:Tendsto M atTop atTop)(f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g):
    Tendsto (fun k=>((M k*sqrt (M k):ℝ):ℂ)*∫z in h.pin k,h.test f g k z ∂h.law k) atTop (𝓝 (h.limit f g)):=
   physical_terminal_marked_law h.ap h.ab M P large h.L h.w h.n h.left h.right f g fc gc h.target

theorem four_wing_two_exact_areas (v w:AreaMarkSequence M P)(large:Tendsto M atTop atTop)
    (f g h j:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(hc:Continuous h)(jc:Continuous j):
    Tendsto (fun k=>((M k*sqrt (M k):ℝ):ℂ)^2*
       ∫z in (v.pin k)×ˢ(w.pin k),(v.test f g k z.1)*(w.test h j k z.2) ∂((v.law k).prod (w.law k)))
        atTop (𝓝 (v.limit f g * w.limit h j)):=by
  apply ((v.marked large f g fc gc).mul (w.marked large h j hc jc)).congr
  intro k;rw [setIntegral_prod_mul];ring

#print axioms four_wing_two_exact_areas
end AreaMarkSequence
end KiwiLean.R007.BlockFourier.MacroBridge
