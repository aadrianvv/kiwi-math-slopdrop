import KiwiLean.R404.DriveArcMany

/-! Actual segment tests with different western terminals in the same
critical field. The upper endpoint of each terminal is fixed and its
lower endpoint may vary independently with the interior test. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom.Signals
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {x : Site}

def chain (k : ℕ) (b : ℤ) (x : Site) (c : Bool) : Set Signal :=
  {E | ∃ a : ℤ, ∃ P : Rect, Wide 2 k a b ∧ InteriorPort k P ∧ Exact.Segment P ∧
    x ∈ P.sites ∧ event (board k) P (side k a b) c = E}

theorem chain_open (k : ℕ) (b : ℤ) (x : Site) : PositivePrices (chain k b x true) := by
  intro F sub
  apply simultaneous k b x F
  intro E m
  obtain ⟨a,P,s,p,_,root,rfl⟩ := sub E m
  let J : Request k b x := ⟨a,false,1,fun _ => P,s,fun _ => p,
    fun _ _ => Relation.ReflTransGen.single ⟨x,root,root⟩,⟨0,root⟩⟩
  refine ⟨J,?_⟩
  funext n
  simp [J,Request.check,contacts,iUnion_const]

theorem chain_measurable {c : Bool} {E : Signal} (mem : E ∈ chain k b x c) (n) :
    MeasurableSet (E n) := by
  obtain ⟨a,P,_,_,_,_,rfl⟩ := mem
  cases c
  · exact (path_ms _ _ _ false n).compl
  exact path_ms _ _ _ true n

theorem chain_closed (k : ℕ) (b : ℤ) (x : Site) : PositivePrices (chain k b x false) := by
  let flip := fun E : Signal => fun n => flipColors ⁻¹' E n
  have law : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  intro F sub
  have m (n) : MeasurableSet (common F n) := by
    have eq : common F n = ⋂ E : F, E.val n := by ext;simp [common]
    rw [eq]
    exact MeasurableSet.iInter fun i => chain_measurable (sub _ i.property) _
  have ok : ∀ E ∈ F.image flip, reverseEvent E ∈ chain k b x true := by
    intro E h
    obtain ⟨A,m,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,P,s,p,sg,root,rfl⟩ := sub A m
    refine ⟨a,P,s,p,sg,root,?_⟩
    ext n ω
    simp [event,reverseEvent,flip,openPath,signed,flipColors]
  obtain ⟨L,hL⟩ := complemented (chain_open k b x) (fun _ m => chain_measurable m)
    (F.image flip) ok
  refine ⟨L,hL.congr ?_⟩
  intro n
  have same : common (F.image flip) n = flipColors ⁻¹' common F n := by
    ext ω
    simp only [common,mem_ofPred_eq,Finset.forall_mem_image,flip,mem_preimage]
  rw [same,law.measureReal_preimage (m n).nullMeasurableSet]

theorem chain_prices (k : ℕ) (b : ℤ) (x : Site) (c : Bool) :
    chain k b x c ⊆ segments ∧ PositivePrices (chain k b x c) := by
  constructor
  · rintro _ ⟨a,P,s,p,sg,_,rfl⟩
    have := s.kp
    exact ⟨_,_,_,c,by unfold Proper board;dsimp;constructor <;> omega,
      p.inside,s.inside,sg,s.segment,s.sep p,rfl⟩
  cases c
  · exact chain_closed k b x
  exact chain_open k b x

#print axioms chain_prices

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
