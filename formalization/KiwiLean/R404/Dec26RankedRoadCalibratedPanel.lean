import KiwiLean.R404.Dec26RankedRoadActualFloor
import KiwiLean.R404.Dec26JointAdaptiveOpenPorts
import KiwiLean.R404.Dec26OpenPairRead
import KiwiLean.R404.Dec25CorridorConditionalError

/-! No limiting law and no conformal chart: on EVERY integer mesh the
same literal sharp mixed-colour crossing panel is approximated, under
all moving separated genuine annular conditions, by positive-width
ports in the very same configuration. Both widths at every port can
depend on the entire sample and on the observation/condition. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead Arms Corridor
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical

theorem ranked_panel_every_adaptive_width {I:Type*}[Fintype I](Q:I→Query)
    {ρ η:ℝ}(ip:0<η)(thin:2*η<ρ)(k:ℕ){ε:ℝ}(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
     ∀A:Finset Site,A.card≤k→(∀i∈A,∀j∈A,i≠j→2*⌊3*ρ*mesh n⌋₊+1≤latticeDist i j)→
     ∀H:Set Config,genuineDiskRings (ρ*mesh n) ⌊η*mesh n⌋₊ A⊆H→
     ∀p q:Config→I→ℝ,(∀ω i,0<p ω i ∧ p ω i≤1/(m:ℝ) ∧ 0<q ω i ∧ q ω i≤1/(m:ℝ))→
     ∀test:Config→(I→Prop)→Prop,
      |(siteLaw critical).real (H∩{ω|test ω (fun i=>ω∈(Q i).hit n)})/(siteLaw critical).real H-
       (siteLaw critical).real (H∩{ω|test ω (fun i=>ω∈(Q i).openAt (p ω i) (q ω i) n)})/(siteLaw critical).real H|≤ε:=by
  obtain ⟨c,cp,floor⟩:=separated_actual_rings_floor ip thin k
  filter_upwards [finite_every_width Q (mul_pos ep cp)] with m good
  filter_upwards [good,mesh_inf.eventually floor] with n ok denom
  intro A count sep H contains p q widths test
  have lower:c≤(siteLaw critical).real H:=(denom A count sep).trans (measureReal_mono contains)
  have pos:=cp.trans_le lower
  apply (conditional_replacement (siteLaw critical) (B:=⋃i,(Q i).envelope m n) pos ?_).trans
  · exact (div_le_iff₀ pos).mpr (ok.1.trans (mul_le_mul_of_nonneg_left lower ep.le))
  intro ω _ safe
  have eqn:(fun i=>ω∈(Q i).hit n)=(fun i=>ω∈(Q i).openAt (p ω i) (q ω i) n):=by
    funext i
    apply propext
    obtain ⟨lp,up,lq,uq⟩:=widths ω i
    exact (ok.2 ω safe i (Q i).colour (p ω i) (q ω i) lp up lq uq).symm
  exact iff_of_eq (congrArg (test ω) eqn)

#print axioms ranked_panel_every_adaptive_width
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
