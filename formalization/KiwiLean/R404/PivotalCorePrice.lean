import KiwiLean.R404.PivotalPhysical
import KiwiLean.R404.PivotalPassage
import KiwiLean.R404.Dec23DefectDyadicPrice
import KiwiLean.R404.TriangularPivotalScales
import KiwiLean.R404.SwitchMicro
import KiwiLean.R404.SwitchComparison

/-! # The angular pivotal is bounded by the four-arm disk price

A ball around zero is protected by conformal radius. Each complementary
passage crosses the entire ball with the center indispensable, supplying
two disjoint arms of its color. The critical switch compares the four
arms in arbitrary order with the alternating single-site law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open Pivotal ArmMenger
open scoped Topology

variable {V A : Set Site} {D : Pointed V} {ω : Config} {col : Bool}
    {a b c d : ℝ} {t : ℕ}

theorem boundary_far (room : 2*(t:ℝ)+1 ≤ radius V / 1024) {i : Site} {s : ℝ}
    (hit : D.edge s ∈ tile i) : i ∉ boxAround 0 t := by
  intro small
  have far := D.edge_mem s
  rw [(show IsOpen (tileRegion V) from isOpen_interior).frontier_eq] at far
  apply far.2
  apply center_room D.toDiskMap
  rw [mem_ball]
  have low : (latticeDist 0 i:ℝ) ≤ t := by
    exact_mod_cast (show latticeDist 0 i ≤ t from small)
  have size := euclideanRadius_le_two_latticeDist_zero i
  have near := dist_triangle (D.edge s) (center i) 0
  rw [dist_zero_right (center i),center_norm] at near
  linarith only [low,size,near,room,tile_distance hit]

theorem Passage.pair (p : Passage D ω col a b c d) (tp : 1 ≤ t)
    (room : 2*(t:ℝ)+1 ≤ radius V / 1024) :
    Nonempty (ColorArmBundle (Fin 2)
      (fun _ => {x | ω x = col} ∩ (boxAround 0 (1-1))ᶜ) 0 1 t) := by
  obtain ⟨x,y,path,avoid,⟨_,_,u⟩,⟨_,_,v⟩⟩ := p.crosses
  obtain ⟨P,simple,covered⟩ := exists_simple_walk path
  have through : 0 ∈ P.support := by
    by_contra miss
    apply avoid
    have q := walk_interval P (Nat.zero_le P.length) le_rfl
    rw [P.getVert_zero,P.getVert_length] at q
    apply q.mono
    rintro _ ⟨i,_,rfl⟩
    exact ⟨covered _ (P.getVert_mem_support _),fun eq =>
      miss ((show P.getVert i = 0 from eq) ▸ P.getVert_mem_support i)⟩
  obtain ⟨B⟩ := two_arms_of_transit (by norm_num : 0 < (1:ℕ)) tp P simple covered
    (boundary_far room u) (boundary_far room v)
    ⟨0,through,by simp [boxAround,latticeDist_self]⟩
  refine ⟨{ B with colored := ?_ }⟩
  intro i x hx
  obtain ⟨⟨⟨_,color⟩,out⟩,inside⟩ := B.colored i hx
  exact ⟨⟨color.resolve_left (by rintro rfl;exact out (by simp [boxAround,latticeDist_self])),out⟩,inside⟩

theorem pivot_phase {Q : Quad} (marked : MarkedQuad Q) (tp : 1 ≤ t)
    (room : 2*(t:ℝ)+1 ≤ radius Q.sites / 1024) :
    pivotal Q.event 0 ⊆ phaseEvent 2 0 1 t := by
  obtain ⟨_,dom,_,_,tip,tag,rfl⟩ := marked
  intro ω piv
  obtain ⟨w,b⟩ := passages dom tip tag piv
  exact ⟨annularJoin (w.pair tp room).some (b.pair tp room).some⟩

theorem phase_disk :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 12 < t →
      phaseCost critical 2 0 1 t ≤ C * Clock.weight (Clock.diskExit ((t:ℝ)/2)) := by
  obtain ⟨C,p,le⟩ := Switch.micro_stars
  refine ⟨C*3,by positivity,?_⟩
  intro t tp
  rw [mul_assoc]
  exact (le 1 t le_rfl (by norm_num) tp).trans
    (mul_le_mul_of_nonneg_left (Switch.stars_price (by omega)) p.le)

theorem pivotal_disk :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Quad), MarkedQuad Q → ∀ t : ℕ, 12 < t →
      2*(t:ℝ)+1 ≤ radius Q.sites / 1024 →
      price Q ≤ C * Clock.weight (Clock.diskExit ((t:ℝ)/2)) := by
  obtain ⟨C,p,le⟩ := phase_disk
  exact ⟨C,p,fun _ m t tp room =>
    (measureReal_mono (pivot_phase m (by omega) room)).trans (le t tp)⟩

#print axioms pivot_phase
#print axioms pivotal_disk
end KiwiLean.R404.Triangular.PivotalAngle
