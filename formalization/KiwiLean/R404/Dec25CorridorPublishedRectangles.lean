import KiwiLean.R404.Dec25CorridorMovingRectangularRead
import KiwiLean.R404.Dec25CorridorFixedScaleRooms

/-! A true leaf read is reduced to fixed, unmarked one-colour component
ensembles at positive Cartesian diameter cutoff. Discrete lower and upper
approximants must enclose their fixed domain's lattice sites; actual dual
sides of the lower one approach its physical boundary. These two explicit
facts about the chosen canonical discretization, together with the ordinary
fixed-domain coupling and similarity of its marginal laws, are all that
is needed. No law for a moving domain/bank, no assumed marked hit
convergence, and no independence of different domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

theorem sharp_leaf_from_canonical_components {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsFiniteMeasure μ](F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (D P Q:ℕ→Rect)(R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (col:Bool)(c lo hi:ℝ×ℝ)(kernel:aboutKernel c lo hi)(axis:PortLimit R D lo hi)
    (a b:Bool→ℝ×ℝ){g:ℝ}(gp:0<g)
    (pg:PortLimit R P (a false) (b false))(qg:PortLimit R Q (a true) (b true))
    (gap:AxisGap (a false) (b false) (a true) (b true) g)
    (geometry:∀ᶠ n in atTop,(P n).inside (D n) ∧ (Q n).inside (D n) ∧
        (P n).xlo≤(P n).xhi ∧ (P n).ylo≤(P n).yhi ∧ (Q n).xlo≤(Q n).xhi ∧ (Q n).ylo≤(Q n).yhi)
    (V:Bool→ℕ→ℕ→Set Site)(fv:∀j i n,(V j i n).Finite)
    (enc:∀j i,∀ᶠ n in atTop,axialAt (R n) ⁻¹' aboutRect c lo hi (roomFactor j i) ⊆ V j i n)
    (wall:∀i (ε:ℝ),0<ε→∀ᶠ n in atTop,∀w∈domainDual (V false i n) (R n),
      ∃z∈frontier (nativeAxes ⁻¹' aboutRect c lo hi (roomFactor false i)),dist w z<ε)
    (K:Ω→CartesianEnsemble)(mk:Measurable K)
    (B:Bool→ℕ→Ω→CartesianEnsemble)(mb:∀j i,Measurable (B j i))
    (sim:∀j i,Measure.map (B j i) μ = Measure.map
      (fun x=>imageBag (c.1+c.2/2,Real.sqrt 3*c.2/2) (roomFactor j i) (K x)) μ)
    (matchLaw:∀j i (e:ℝ),0<e→Tendsto (fun n=>μ {ω|¬matched
      (finiteColourBag (R n) (V j i n) (fv j i n) (F n ω) col (roomFactor j i*(g/8))) (B j i ω) e}) atTop (𝓝 0)):
    eventCauchy μ (fun n=>F n ⁻¹' colourCross (D n).sites (P n).sites (Q n).sites col):=by
  apply sharp_leaf_from_fixed_rooms μ F mp D P Q R rp inf col a b gp pg qg gap geometry V fv
    (fun j i=>roomFactor j i*(g/8)) _ (fixed_room_fit R rp inf D c lo hi kernel axis V
    (fv false) enc wall) _ roomFactor roomFactor_tends K mk B mb sim matchLaw
  intro j i
  have B:=mul_le_mul_of_nonneg_right (roomFactor_spec j i).2.le (show 0≤g/8 by linarith)
  linarith

#print axioms sharp_leaf_from_canonical_components
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
