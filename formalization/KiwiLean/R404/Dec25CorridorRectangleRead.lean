import KiwiLean.R404.Dec25CorridorRectangleCCK
import KiwiLean.R404.Dec25CorridorSeparationFromLimits

/-! No microscopic bound or microscopic separation is an input. An
ordinary unmarked CCK component ensemble at a single cutoff and the
limits of the four terminal edges suffice for each sharp crossing. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical

theorem rectangular_leaf_read {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (col:Bool)(a b:Bool→ℝ×ℝ){g:ℝ}(gp:0<g)
    (pg:PortLimit R P (a false) (b false))(qg:PortLimit R Q (a true) (b true))
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (geometry:∀ᶠ n in atTop,(P n).inside (D n) ∧ (Q n).inside (D n) ∧
        (P n).xlo≤(P n).xhi ∧ (P n).ylo≤(P n).yhi ∧ (Q n).xlo≤(Q n).xhi ∧ (Q n).ylo≤(Q n).yhi)
    (K:Ω→CartesianEnsemble)(mk:@Measurable Ω CartesianEnsemble _ (borel _) K)
    (matchLaw:∀h:ℝ,0<h→Tendsto (fun n=>μ {ω|¬matched
      (colouredRoomBag (R n) (D n) (F n ω) col (g/4)) (K ω) h}) atTop (𝓝 0)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  obtain ⟨A,hA⟩:=separated_port_limits R rp P Q _ _ _ _ pg qg gp gap
  apply rectangular_read_from_matching μ F mp D P Q R rp inf col a b gp (show 0<g/4 by linarith) A
    pg qg gap _ K mk matchLaw
  filter_upwards [geometry,hA] with n geo facts
  rcases geo with ⟨pa,qa,pl,pu,ql,qu⟩
  refine ⟨pa,qa,pl,pu,ql,qu,facts.1,facts.2.1,?_⟩
  intro x hx z hz;linarith only [facts.2.2 x hx z hz]

#print axioms rectangular_leaf_read
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
