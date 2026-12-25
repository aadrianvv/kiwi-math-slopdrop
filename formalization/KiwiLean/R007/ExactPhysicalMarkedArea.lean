import KiwiLean.R007.ExactMarkedControls
import KiwiLean.R007.ExactMarkedJointLLT
import KiwiLean.R007.ExactPhysicalRegressionGram
/-! Genuine joint characteristic on a single *exact integer area* for
the two original late Gibbs wings. Any two continuous loads are allowed,
with different weights on the two wings. No unmarked reserve, parity
condition, or nondegeneracy of the marks is imposed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology Interval

def wingPairLaw {w:ℕ}(p:Fin w→unitInterval):Measure ((Fin w→ℕ)×(Fin w→ℕ)):=
   (blockLaw p).prod (blockLaw p)
instance {w:ℕ}(p:Fin w→unitInterval):IsProbabilityMeasure (wingPairLaw p):=by
  unfold wingPairLaw blockLaw;infer_instance

theorem physical_terminal_marked_law {a b ξ:ℝ}(ap:0<a)(ab:a<b)(M:ℕ→ℝ)(P:∀k,0<M k)(large:Tendsto M atTop atTop)
    (L w n:ℕ→ℕ)(left:Tendsto (fun k=>knot (M k) (L k) 0) atTop (𝓝 a))
    (right:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 b))(f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)
    (target:Tendsto (fun k=>(2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-(n k:ℝ))/(M k*sqrt (M k))) atTop (𝓝 ξ)):
    let p:=fun k=>@rawRates (w k) (M k) (P k) (L k)
    Tendsto (fun k=>((M k*sqrt (M k):ℝ):ℂ)*(∫x in {z|combinedArea (L k+1) z=n k},
        combinedMark (p k) (scalarRecord (M k) (L k) f) (scalarRecord (M k) (L k) g) x ∂wingPairLaw (p k)))
      atTop (𝓝 (markedSlice (areaCoeff a b) (crossCoeff a b f g) (markCoeff a b f g) ξ/((2*Real.pi:ℝ):ℂ))):=by
  intro p
  let N:=fun k=>w k/2
  obtain ⟨c,B,ρ,K,cp,bp,rp,kp,E⟩:=true_marked_controls ap ab M P large L w n left right f g fc
  obtain ⟨J,T⟩:=eventually_atTop.1 E
  let sh:=fun k:ℕ=>k+J
  have H(k):=T (sh k) (by dsimp[sh];omega)
  have size:Tendsto (fun k=>M (sh k)) atTop atTop:=(tendsto_add_atTop_iff_nat J).2 large
  obtain ⟨S,hi,tail⟩:=arc_physical_scale (fun k=>M (sh k)) (fun k=>N (sh k)) (fun k=>(H k).1) size cp bp rp
    (fun k=>(H k).2.2.1) (fun k=>(H k).2.2.2.1)
  apply (tendsto_add_atTop_iff_nat J).mp
  apply priced_marked_lattice (fun k=>wingPairLaw (p (sh k))) (fun k=>combinedArea (L (sh k)+1))
      (fun k=>combinedMark (p (sh k)) (scalarRecord (M (sh k)) (L (sh k)) f) (scalarRecord (M (sh k)) (L (sh k)) g))
      (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) (fun _ _=>(norm_phase _).le)
      (fun k=>n (sh k)) (fun k=>N (sh k)) (fun k=>M (sh k)*sqrt (M (sh k)))
      (fun k=>(H k).2.1) (fun k=>mul_pos (P _) (sqrt_pos.mpr (P _))) (by positivity:0<1/c^3) rp kp.le
      (areaCoeff_pos ap ab) S hi tail (fun k=>(H k).2.2.2.2)
  intro z
  have X:=combined_horizon_point ap M P large L w n left right ab.le f g fc gc z target
  rw [genuine_pair_profile ap ab.le f g fc gc ξ z] at X
  exact (tendsto_add_atTop_iff_nat J).2 X

#print axioms physical_terminal_marked_law
end KiwiLean.R007.BlockFourier.MacroBridge
