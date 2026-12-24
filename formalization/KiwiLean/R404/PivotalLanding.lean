import KiwiLean.R404.PivotalTwins
import KiwiLean.R398.PeelMarks

/-! # Landing on literal marked sides

A patch about the midpoint of an angular interval cannot meet
either end, including when one end is the cut of the chart. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped Topology

variable {V : Set Site} (D : Pointed V)

def arrow (t : ℝ) := D.d * direction t

theorem arrow_norm (t : ℝ) : ‖arrow D t‖ = 1 := by
  rw [arrow,norm_mul,D.unit,Boundary.unit,one_mul]

theorem arrow_at {x y : Site} (e : Exposed V x y) :
    arrow D (D.offset (middle x y)) = D.project (middle x y) := by
  have eq := D.edge_offset e.mem
  have left := D.left (D.closed (D.offset (middle x y)))
  change D.project (D.edge _) = _ at left
  rw [eq] at left
  exact left.symm

variable {D} {h M a b c d t : ℝ}

structure Room (h a b : ℝ) : Prop where
  low : 0 ≤ a
  high : b ≤ 2*π
  wide : 32*h ≤ b-a

theorem Room.capture (gap : Room h a b) (hp : 0 < h) (lo : 0 ≤ t) (hi : t ≤ 2*π)
    (close : dist (arrow D t) (arrow D ((a+b)/2)) ≤ 4*h) : t ∈ Ioo a b := by
  rw [arrow,arrow,dist_eq_norm,← mul_sub,norm_mul,D.unit,one_mul,← dist_eq_norm] at close
  obtain ⟨k,le⟩ := Boundary.lift t ((a+b)/2)
  have bound := abs_le.mp le
  rcases lt_trichotomy k 0 with neg|eq|pos
  · have cmp : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt neg
    have := mul_le_mul_of_nonneg_right cmp two_pi_pos.le
    linarith only [this,lo,bound.2,close,gap.high,gap.wide,hp]
  · rw [eq,Int.cast_zero,zero_mul,sub_zero] at bound
    constructor <;> linarith only [bound.1,bound.2,close,gap.wide,hp]
  have cmp : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt pos
  have := mul_le_mul_of_nonneg_right cmp two_pi_pos.le
  linarith only [this,hi,bound.1,close,gap.low,gap.wide,hp]

structure Landing (D : Pointed V) (a b h M : ℝ) (T : Set Site) : Prop where
  inside : T ⊆ V
  bound : ∀ i ∈ T, ‖center i‖ ≤ 2*accessBound M h+1
  contacts : ∀ i ∈ T, ∀ j, Exposed V i j → D.offset (middle i j) ∈ Ioo a b
  path : ∃ v i j : Site, adjacent 0 v ∧ Exposed V i j ∧ Walk T v i

theorem landing {T : Set Site} (gap : Room h a b) (hp : 0 < h)
    (acc : Access D.toDiskMap (arrow D ((a+b)/2)) h M T) : Landing D a b h M T := by
  refine ⟨acc.inside,acc.bound,?_,acc.path⟩
  intro i hi j e
  apply gap.capture (D := D) hp (D.offset_pos _).le (D.offset_le _)
  rw [arrow_at D e]
  exact (acc.contacts i hi j e).trans (by linarith only [hp])

structure ScaleRoom (D : Pointed V) (h M : ℝ) : Prop where
  top : radius V ≤ M
  large : 2 ≤ legRatio * radius V
  pos : 0 < h
  small : h ≤ legRatio/16
  mesh : D.Mesh (h/16)

theorem ScaleRoom.pair (ready : ScaleRoom D h M)
    (first : Room h a b) (second : Room h c d) (ord : b ≤ c) :
    ∃ T U, Landing D a b h M T ∧ Landing D c d h M U ∧ isolated T U := by
  have gap : 4*h ≤ dist (arrow D ((a+b)/2)) (arrow D ((c+d)/2)) := by
    by_contra! lt
    rw [dist_comm] at lt
    have mid := first.capture ready.pos
      (by linarith only [second.low,second.wide,ready.pos])
      (by linarith only [second.high,second.wide,ready.pos]) lt.le
    linarith only [mid.2,ord,second.wide,ready.pos]
  obtain ⟨T,U,g,f,off⟩ := twin_tracks (arrow_norm D _) (arrow_norm D _) ready.top ready.large
    ready.pos ready.small ready.mesh gap
  exact ⟨T,U,landing first ready.pos g,landing second ready.pos f,off⟩

#print axioms ScaleRoom.pair
end KiwiLean.R404.Triangular.PivotalAngle
