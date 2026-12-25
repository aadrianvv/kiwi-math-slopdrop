import KiwiLean.R404.Dec25CorridorCCKSoftReads
import KiwiLean.R404.Dec25CorridorPhysicalRectangles

/-! No direct convergence of sharp terminal observables is assumed.
The bounded-domain CCK matching at one ordinary Cartesian cutoff and
the unbiased triangular site law suffice, even for limiting segments
on the boundary or for banks which approach the wall at unprescribed
rates. No product of disjoint-domain or colour probabilities occurs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open RimRead Filter Set MeasureTheory TopologicalSpace KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical

theorem rectangular_read_from_matching {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (col:Bool)(a b:Bool→ℝ×ℝ){g e:ℝ}(gp:0<g)(ep:0<e)(A:ℕ)
    (pg:PortLimit R P (a false) (b false))(qg:PortLimit R Q (a true) (b true))
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (geometry:∀ᶠ n in atTop,(P n).inside (D n) ∧ (Q n).inside (D n) ∧
        (P n).xlo≤(P n).xhi ∧ (P n).ylo≤(P n).yhi ∧ (Q n).xlo≤(Q n).xhi ∧ (Q n).ylo≤(Q n).yhi ∧
        (P n).smallAt (R n) ((A:ℝ)-1) ∧ (Q n).smallAt (R n) ((A:ℝ)-1) ∧
        ∀x∈(P n).sites,∀z∈(Q n).sites,2*e<(latticeDist x z:ℝ)/R n)
    (K:Ω→CartesianEnsemble)(mk:@Measurable Ω CartesianEnsemble _ (borel _) K)
    (matchLaw:∀h:ℝ,0<h→Tendsto (fun n=>μ {ω|¬matched
      (colouredRoomBag (R n) (D n) (F n ω) col (g/4)) (K ω) h}) atTop (𝓝 0)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  apply eventCauchy_approx μ
  intro ε pos
  obtain ⟨m,hm,physical⟩:=((eventually_gt_atTop (0:ℕ)).and (physical_rectangle_ports R rp inf A ep pos)).exists
  have inv:0<1/(m:ℝ):=by positivity
  obtain ⟨q,qp,qm,cauchy⟩:=cck_soft_reads μ F (fun n=>(mp n).measurable) D R col a b gp inv gap K mk matchLaw
  refine ⟨_,cauchy,?_⟩
  filter_upwards [physical,geometry,soft_port_bracket R rp inf P (a false) (b false) pg qp qm,
     soft_port_bracket R rp inf Q (a true) (b true) qg qp qm] with n p G hp hq
  obtain ⟨pin,qin,px,py,qx,qy,ps,qs,far⟩:=G
  have bound:=p (D n) (P n) (Q n) pin qin px py qx qy ps qs far
  exact (coupled_middle_cross μ (mp n) (D n).sites (P n).sites (Q n).sites
    _ _ _ _ col hp.1 hq.1 hp.2 hq.2).trans bound.le

#print axioms rectangular_read_from_matching
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

