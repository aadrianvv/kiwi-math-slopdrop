import KiwiLean.R404.DrivePanelUnion
import KiwiLean.R398.Dec23CriticalColorReversal

/-! A family of actual AveragePrices panels with arbitrary
integer shapes. Every interior terminal is paired with all four
walls. All tests are increasing and read one iid coloring. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead


open KiwiLean.R404.GPSRoom.Signals
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {k n : ℕ} {ι : Type} (P : ι → Rect)

def JoinedPorts :=
  ∀ i j : ι, Relation.ReflTransGen (fun i j => ((P i).sites ∩ (P j).sites).Nonempty) i j

theorem network_connected (joined : JoinedPorts P) (k : ℕ) :
    IsPreconnected (network k P) := by
  apply IsPreconnected.iUnion_of_reflTransGen (fun i => window_connected k (P i))
  intro i j
  induction joined i j with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨x,hx,hy⟩ := h
    exact ih.tail ⟨_,window_mem hx k,window_mem hy k⟩

variable [Fintype ι]

def panel (k : ℕ) (P : ι → Rect) : Finset Signal :=
  Finset.univ.image fun i : ι × Side => event (board k) (P i.1) (wall k i.2) false

theorem panel_price (k n : ℕ) :
    Exact.mass (common (panel k P) n) = 1 - Exact.mass (⋃ i, arm k (P i) n) := by
  have law : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  have me : MeasurableSet (⋃ i, arm k (P i) n) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => path_ms _ _ _ true _
  have eq : common (panel k P) n = flipColors ⁻¹' (⋃ i, arm k (P i) n)ᶜ := by
    ext ω
    simp only [common,panel,Set.mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
    simp [Prod.forall,arm,event,signed,openPath,flipColors]
  unfold Exact.mass
  rw [eq,law.measureReal_preimage me.compl.nullMeasurableSet,
    probReal_compl_eq_one_sub me]

theorem panel_limit (kp : 0 < k) (inside : ∀ i, InteriorPort k (P i))
    (joined : JoinedPorts P) (root : ∃ i, 0 ∈ (P i).sites) :
    ∃ L, Tendsto (fun n => Exact.mass (common (panel k P) n)) atTop (𝓝 L) := by
  obtain ⟨i,hi⟩ := root
  obtain ⟨L,lim⟩ := network_price P kp inside (network_connected P joined k)
    (mem_iUnion.mpr ⟨i,window_zero hi k⟩)
  exact ⟨1-L,(lim.const_sub 1).congr fun n => (panel_price P k n).symm⟩

theorem segment_panel_prices (kp : 0 < k) (inside : ∀ i, InteriorPort k (P i))
    (sg : ∀ i, Exact.Segment (P i)) (joined : JoinedPorts P) (root : ∃ i, 0 ∈ (P i).sites) :
    (∀ E ∈ panel k P, E ∈ segments) ∧ ∃ L, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, (siteLaw critical).real (common (panel k P) j)) / n)
        atTop (𝓝 L) := by
  constructor
  · intro E mem
    obtain ⟨⟨i,s⟩,_,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨_,_,_,false,by unfold Proper board;dsimp;constructor <;> omega,
      (inside i).inside,wall_inside _ _,sg i,wall_segment kp s,(inside i).separate s,rfl⟩
  obtain ⟨L,lim⟩ := panel_limit P kp inside joined root
  exact ⟨L,lim.cesaro.congr fun n => by rw [div_eq_inv_mul];rfl⟩

#print axioms panel_limit
#print axioms segment_panel_prices

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
