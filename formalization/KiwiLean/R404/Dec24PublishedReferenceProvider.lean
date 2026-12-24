import KiwiLean.R404.Dec24ReferenceRectangleNear
import KiwiLean.R404.Dec24ReferenceFarBias
import KiwiLean.R404.Dec24NolinProvedAmplification
import KiwiLean.R404.Dec24DiskBoundaryCoasts
/-! Genuine finite full-plane near-critical one- and rectangle estimates at
*every* homogeneous bias. This endpoint has no presupposed comparison of
characteristic lengths, no matching of rhombus/disk prefactors, and no
assumption about the reference shell. Scale amplification, disk conversion,
and far-from-critical extrapolation are native. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory Filter Clock
open scoped Topology
theorem reference_rectangles_from_ordinary_sources
    {ε ρ G B b c d C:ℝ}{D:ℝ→Set Site}{free:Bool}
    (ep:0<ε)(eh:ε<1/2)
    (family:∀ e:ℝ,0<e→e<1/2→∃ q g η:ℝ,PublishedStrips e q g η)
    (upper:PublishedUpperProduct ε ρ G free)(gpos:0<G)
    (decay:PublishedMinorityRectangle ε B b)(B0:0<B)(b0:0<b)(ρ0:0<ρ)
    (oneWord:PublishedOneWord)(cp:0<c)(dp:0<d)
    (circles:∀ᶠ R in atTop,BoundaryCircle (D R) R C)
    (sharp4:PowerOrder (fun R=>annularWeight (D R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ReferenceRectangleInputs := by
  obtain ⟨q,g,η,P⟩:=family ε ep eh
  have arm4:=center_from_physical_order (disk_domains_of_boundary_circles circles) cp sharp4
  obtain ⟨θ,A,B₀,c₀,hθ,hθ',hA,hB,hc,near⟩:=
    near_reference_rectangle_inputs P upper gpos decay B0 b0 ρ0
      (length_amplification_from_strips family) oneWord cp dp arm4 sharp1
  exact referenceRectangles_of_near_bias hθ hθ'.le hA.le hB.le hc near
#print axioms reference_rectangles_from_ordinary_sources
end KiwiLean.R404.Triangular.OrdinaryArms
