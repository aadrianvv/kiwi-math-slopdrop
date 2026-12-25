import KiwiLean.R404.Dec25CorridorReferenceRings
import KiwiLean.R404.Dec25CorridorOpenWitnessPrice

/-! A purely scalar upper bound for ordinary alternating arm prices
suffices, together with the one-sided positive-witness assertion.
Neither a two-color joint law on translated arms nor a converse
finite-mesh witness implication is postulated here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter TopologicalSpace MeasureTheory Rim Clock DiskThreshold GPSBoundary
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Topology Classical
variable [MetrizableSpace Bound]

theorem ranked_conditioning_from_open_arm_prices {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (charts:DomainCharts)(G:ℕ→Ω→Config)(law:∀n,MeasurePreserving (G n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (S:Ω→Bound)(ms:Measurable S)
    (conv:∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (G n w)) atTop (𝓝 (S w)))
    (source:∀ρ η:ℝ,0 < η → 2*η < ρ →
      ∃U:Set Bound,MeasurableSet U ∧
        (∀ᵐ w ∂μ,S w∈U → ∀ᶠ n in atTop,G n w∈centeredArmRead (R n) ρ η) ∧
        ∀ε:ℝ,0<ε→∀ᶠ n in atTop,
          (siteLaw critical).real (centeredArmRead (R n) ρ η)≤(μ.map S).real U+ε)
    {e γ:ℝ}(ep:0<e)(gp:0<γ){k:ℕ}(y:Fin k→ℝ×ℝ)(inj:Function.Injective y):
    ∃ρ:ℝ,0<ρ ∧ 4*ρ<e ∧ Pairwise (fun i j=>7*ρ<γ*dist (y i) (y j)) ∧
       ∃ᶠ η in 𝓝[>] (0:ℝ),0<η ∧ η<ρ/4 ∧
        let A:=fun n=>Finset.univ.image (fun i=>latticeFloorSite (⌊γ*R n⌋₊+1:ℝ) (y i))
        let C:=fun n=>Rim.rings (ρ*R n) ⌊η*R n⌋₊ (A n)
        eventCauchy μ (fun n=>G n ⁻¹' C n) ∧ ∃c:ℝ,0<c ∧ ∀ᶠ n in atTop,c≤(siteLaw critical).real (C n):=by
  apply ranked_conditioning_from_one_realization μ charts G law R rp inf S ms conv _ ep gp y inj
  intro ρ η ip gap
  obtain ⟨U,um,lower,upper⟩:=source ρ η ip gap
  have ma(n:ℕ):MeasurableSet (centeredArmRead (R n) ρ η):=by
    have eq: centeredArmRead (R n) ρ η=faceDisk (ρ*R n) ⌊η*R n⌋₊:=
      Set.ext (fixed_physical_annulus (rp n) ip.le)
    rw [eq];exact face_measurable _ _
  refine ⟨U,um,read_from_lower_and_scalar μ _ _ (fun n=>(law n).measurable (ma n)) (ms um) lower ?_⟩
  intro ε pos
  filter_upwards [upper ε pos] with n cost
  rw [(law n).measureReal_preimage (ma n).nullMeasurableSet]
  have pin:MeasurePreserving S μ (μ.map S):=⟨ms,rfl⟩
  rw [pin.measureReal_preimage um.nullMeasurableSet]
  exact cost

#print axioms ranked_conditioning_from_open_arm_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
