import KiwiLean.R404.Dec25CorridorCommonRoomAperture
import KiwiLean.R404.Dec25CorridorRectangleRead

/-! Working stochastic front door: arbitrary moving rectangular domain,
two moving sharp banks (possibly segments, points, or flush to its
wall), and no prior about that moving domain at all. The ordinary
unlabelled CCK theorem is requested solely on a countable pair of
fixed lower/upper comparison rooms. Only ordinary similarity *in law*
is used between those continuum ensembles. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

theorem sharp_leaf_from_fixed_rooms {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (col:Bool)(a b:Bool→ℝ×ℝ){g:ℝ}(gp:0<g)
    (pg:PortLimit R P (a false) (b false))(qg:PortLimit R Q (a true) (b true))
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (geometry:∀ᶠ n in atTop,(P n).inside (D n) ∧ (Q n).inside (D n) ∧
        (P n).xlo≤(P n).xhi ∧ (P n).ylo≤(P n).yhi ∧ (Q n).xlo≤(Q n).xhi ∧ (Q n).ylo≤(Q n).yhi)
    (V:Bool→ℕ→ℕ→Set Site)(fv:∀j i n,(V j i n).Finite)
    (cut:Bool→ℕ→ℝ)(small:∀j i,cut j i≤g/4)
    (fit:∀i,∀ᶠ n in atTop,V false i n ⊆ (D n).sites ∧ (D n).sites ⊆ V true i n)
    (ctr:ℝ×ℝ)(s:Bool→ℕ→ℝ)(hs:∀j,Tendsto (s j) atTop (𝓝 1))
    (K:Ω→CartesianEnsemble)(mk:Measurable K)
    (B:Bool→ℕ→Ω→CartesianEnsemble)(mb:∀j i,Measurable (B j i))
    (sim:∀j i,Measure.map (B j i) μ = Measure.map (fun x=>imageBag ctr (s j i) (K x)) μ)
    (matchLaw:∀j i (e:ℝ),0<e→Tendsto (fun n=>μ {ω|¬matched
      (finiteColourBag (R n) (V j i n) (fv j i n) (F n ω) col (cut j i)) (B j i ω) e}) atTop (𝓝 0)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  obtain ⟨A,hA⟩:=separated_port_limits R rp P Q _ _ _ _ pg qg gp gap
  apply eventCauchy_approx μ
  intro ε pos
  obtain ⟨m,hm,physical⟩:=((eventually_gt_atTop (0:ℕ)).and
    (physical_rectangle_ports R rp inf A (show 0<g/4 by linarith) pos)).exists
  have inv:0<1/(m:ℝ):=by positivity
  obtain ⟨q,qp,qm,cauchy⟩:=moving_aperture_from_fixed_rooms μ F (fun n=>(mp n).measurable)
    (fun n=>(D n).sites) R col a b gp inv gap V fv cut small fit ctr s hs K mk B mb sim matchLaw
  refine ⟨_,cauchy,?_⟩
  filter_upwards [physical,geometry,hA,soft_port_bracket R rp inf P (a false) (b false) pg qp qm,
     soft_port_bracket R rp inf Q (a true) (b true) qg qp qm] with n p G dims hp hq
  obtain ⟨pin,qin,px,py,qx,qy⟩:=G
  have sep (x:Site)(hx:x∈(P n).sites)(z:Site)(hz:z∈(Q n).sites):2*(g/4)<(latticeDist x z:ℝ)/R n:=by
    linarith only [dims.2.2 x hx z hz]
  have bound:=p (D n) (P n) (Q n) pin qin px py qx qy dims.1 dims.2.1 sep
  exact (coupled_middle_cross μ (mp n) (D n).sites (P n).sites (Q n).sites
    _ _ _ _ col hp.1 hq.1 hp.2 hq.2).trans bound.le

#print axioms sharp_leaf_from_fixed_rooms
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
