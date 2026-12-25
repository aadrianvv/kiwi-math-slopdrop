import KiwiLean.R404.Dec25CorridorRectangularShell
import KiwiLean.R404.Dec25CorridorSeamCoupling

/-! A cut certificate at an actual pair of physical rails: all quantities
are literal lattice sets on the original critical coupling. The entry
conditions are only geometry of the uncolored cells, ports and rails. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R404.GPSRoom
open scoped Classical

structure CutFrame (lo hi base:ℤ)(r h H n:ℕ)(X Y:Finset ℤ)(D P Q:Set Site):Prop where
  scale : r+2≤h
  microscopic : 20≤r+(h+1)
  macroscopic : r+(h+1)≤H
  nonzero : 0<r
  railGap : (r:ℤ)+(h+1:ℕ)<hi-lo
  clear : ∀b,offLevels X (rail lo hi b) (h+1)
  domain : FixedBy X Y D
  source : FixedBy X Y P
  sink : FixedBy X Y Q
  span : ∀z∈D,base≤z.2 ∧ z.2<base+((n*r:ℕ):ℤ)
  bankGap : ∀a∈P,∀b∈Q,2*H<latticeDist a b

theorem physical_cut_price {K:ℝ}(kp:0≤K)
    (shell: ∀c:Site,∀r h:ℕ,1≤r → r≤h → (siteLaw critical).real {u | shellArms 2 u c r h}≤K*((r:ℝ)/h)^(5/4:ℝ)):
    ∃ C ξ:ℝ,0<C ∧ 0<ξ ∧ ∀ {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]
      {g:Ω→Config},MeasurePreserving g μ (siteLaw critical) →
      ∀ (lo hi base:ℤ)(r h H n:ℕ)(X Y:Finset ℤ)(D P Q:Set Site)(b:Bool),
      CutFrame lo hi base r h H n X Y D P Q →
      μ.real (errors {x|across (D∩openSites (sameColour b (g x))) P Q}
        {x|accepts (fun i:Bool×Fin n=>i.1) (physicalBits lo hi base r n (h+1) Y D P Q b (g x))})
      ≤ (2*n:ℕ)*(K*((((r+2:ℕ):ℝ))/h)^(5/4:ℝ))+(2*Y.card:ℕ)*(C*((((r+(h+1):ℕ):ℝ))/H)^ξ):=by
  obtain ⟨C,ξ,cp,xp,estimate⟩:=rectangular_panel_of_shell kp shell
  refine ⟨C,ξ,cp,xp,?_⟩
  intro Ω _ μ _ g law lo hi base r h H n X Y D P Q b f
  apply (coupled_seam_cost law lo hi base r n (h+1) Y D P Q b).trans
  have batch:=estimate (J:=Unit) X Y D (fun _=>P) (fun _=>Q) (fun _=>b)
    f.scale f.microscopic f.macroscopic f.nonzero f.railGap f.clear f.domain
    (fun _=>f.source) (fun _=>f.sink) f.span (fun _=>f.bankGap)
  simpa only [exists_const] using batch

#print axioms physical_cut_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

