import KiwiLean.R404.Dec25CorridorOriginAnnularSource
import KiwiLean.R404.Dec25CorridorRankedRingFloor
import KiwiLean.R404.Dec25CorridorCalibratedRings

/-! The two facts about the actual ranked denominator on the SAME
sequence: its indicators are jointly Cauchy, and the denominator stays
strictly positive.  The null-parameter exceptions for the first fact
are removed *before* selecting the inner-radius sequence. The second
fact uses four finite, independent, monochromatic rectangle roads only. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter TopologicalSpace MeasureTheory Rim Clock DiskThreshold GPSBoundary
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Topology Classical
variable [MetrizableSpace Bound]

theorem ranked_conditioning_from_fixed_arms {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (charts:DomainCharts)(G:ℕ→Ω→Config)(law:∀n,MeasurePreserving (G n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (S:Ω→Bound)(ms:Measurable S)
    (conv:∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (G n w)) atTop (𝓝 (S w)))
    (origin:∀ρ η:ℝ,0 < η → 2*η < ρ →
      ∃U:Set Bound,MeasurableSet U ∧ ∀(H:ℕ→Ω→Config)(T:Ω→Bound),
        (∀n,MeasurePreserving (H n) μ (siteLaw critical)) → Measurable T → μ.map T=μ.map S →
        (∀ᵐ w ∂μ,Tendsto (fun n=>boundaryFullEncode (R n) (rp n) (H n w)) atTop (𝓝 (T w))) →
        Tendsto (fun n=>μ.real (errors (H n ⁻¹' centeredArmRead (R n) ρ η) (T ⁻¹' U))) atTop (𝓝 0))
    {e γ:ℝ}(ep:0<e)(gp:0<γ){k:ℕ}(y:Fin k→ℝ×ℝ)(inj:Function.Injective y):
    ∃ρ:ℝ,0<ρ ∧ 4*ρ<e ∧ Pairwise (fun i j=>7*ρ<γ*dist (y i) (y j)) ∧
       ∃ᶠ η in 𝓝[>] (0:ℝ),0<η ∧ η<ρ/4 ∧
        let A:=fun n=>Finset.univ.image (fun i=>latticeFloorSite (⌊γ*R n⌋₊+1:ℝ) (y i))
        let C:=fun n=>Rim.rings (ρ*R n) ⌊η*R n⌋₊ (A n)
        eventCauchy μ (fun n=>G n ⁻¹' C n) ∧ ∃c:ℝ,0<c ∧ ∀ᶠ n in atTop,c≤(siteLaw critical).real (C n):=by
  obtain ⟨B,bc,outer⟩:=ranked_rings_from_one_origin μ charts G law R rp inf S ms conv origin
  choose E ec fixed using fun ρ:ℝ=>if h:ρ∈B then
    (show ∃E:Set ℝ,E.Countable ∧ ∀η∉E,ρ∉B→0<η→2*η<ρ→∀γ':ℝ,0≤γ'→∀(k':ℕ)(y':Fin k'→ℝ×ℝ),
        eventCauchy μ (fun n=>G n ⁻¹' Rim.rings (ρ*R n) ⌊η*R n⌋₊
          (Finset.univ.image (fun i=>latticeFloorSite (⌊γ'*R n⌋₊+1:ℝ) (y' i)))) from
      ⟨∅,countable_empty,fun _ _ hn=>(hn h).elim⟩) else
    (by obtain ⟨A,count,all⟩:=outer ρ h; exact ⟨A,count,fun η hi _=>all η hi⟩)
  obtain ⟨ρ,pr,small,far,good,inner⟩:=calibrated_ring_radii y inj ep gp B bc E (fun ρ _=>ec ρ)
  refine ⟨ρ,pr,small,far,inner.mono ?_⟩
  rintro η ⟨lp,near,ok⟩
  have thin:2*η<ρ:=by linarith
  obtain ⟨c,cp,mass⟩:=ranked_rings_floor_from_rectangles charts lp thin k
  refine ⟨lp,near,fixed ρ η ok good lp thin γ gp.le k y,c,cp,?_⟩
  filter_upwards [inf.eventually mass,rounded_support_spacing R rp inf gp pr y far] with n pos sep
  exact pos _ (Finset.card_image_le.trans (by simp)) sep

#print axioms ranked_conditioning_from_fixed_arms
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
