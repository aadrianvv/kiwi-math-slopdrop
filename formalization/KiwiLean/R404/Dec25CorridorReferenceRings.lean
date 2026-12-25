import KiwiLean.R404.Dec25CorridorRankedConditioning
import KiwiLean.R404.Dec25CorridorSingleRealization

/-! All ranked denominator indicators share a common law and retain
positive probability if just ONE original critical coupling reads one
ordinary fixed annulus at the origin. No universal reference-coupling
form of the arm theorem or spatial stationarity of the limit is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter TopologicalSpace MeasureTheory Rim Clock DiskThreshold GPSBoundary
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Topology Classical
variable [MetrizableSpace Bound]

theorem ranked_conditioning_from_one_realization {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (charts:DomainCharts)(G:ℕ→Ω→Config)(law:∀n,MeasurePreserving (G n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (S:Ω→Bound)(ms:Measurable S)
    (conv:∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (G n w)) atTop (𝓝 (S w)))
    (reference:∀ρ η:ℝ,0 < η → 2*η < ρ →
      ∃U:Set Bound,MeasurableSet U ∧
        Tendsto (fun n=>μ.real (errors (G n ⁻¹' centeredArmRead (R n) ρ η) (S ⁻¹' U))) atTop (𝓝 0))
    {e γ:ℝ}(ep:0<e)(gp:0<γ){k:ℕ}(y:Fin k→ℝ×ℝ)(inj:Function.Injective y):
    ∃ρ:ℝ,0<ρ ∧ 4*ρ<e ∧ Pairwise (fun i j=>7*ρ<γ*dist (y i) (y j)) ∧
       ∃ᶠ η in 𝓝[>] (0:ℝ),0<η ∧ η<ρ/4 ∧
        let A:=fun n=>Finset.univ.image (fun i=>latticeFloorSite (⌊γ*R n⌋₊+1:ℝ) (y i))
        let C:=fun n=>Rim.rings (ρ*R n) ⌊η*R n⌋₊ (A n)
        eventCauchy μ (fun n=>G n ⁻¹' C n) ∧ ∃c:ℝ,0<c ∧ ∀ᶠ n in atTop,c≤(siteLaw critical).real (C n):=by
  apply ranked_conditioning_from_fixed_arms μ charts G law R rp inf S ms conv _ ep gp y inj
  intro ρ η ip gap
  obtain ⟨U,um,ref⟩:=reference ρ η ip gap
  refine ⟨U,um,?_⟩
  intro H T lh mt lawT cv
  have meas(n:ℕ):MeasurableSet (centeredArmRead (R n) ρ η):=by
    have eq: centeredArmRead (R n) ρ η=faceDisk (ρ*R n) ⌊η*R n⌋₊:=
      Set.ext (fixed_physical_annulus (rp n) ip.le)
    rw [eq];exact face_measurable _ _
  exact single_coupling_read μ μ (siteLaw critical) (μ.map S) G H
    (fun n=>boundaryFullEncode (R n) (rp n)) (fun n=>(continuous_boundaryFullEncode _ _).measurable)
    law lh S T ⟨ms,rfl⟩ ⟨mt,lawT⟩ conv cv _ meas U um ref

#print axioms ranked_conditioning_from_one_realization
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
