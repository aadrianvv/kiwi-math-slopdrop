import KiwiLean.R404.PivotalMirror

/-! # Starting the pivotal scan at the opposite marked corner -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped Topology ComplexConjugate

structure Same (Q R : Quad) : Prop where
  number : Q.sites.ncard = R.sites.ncard
  radius_eq : radius Q.sites = radius R.sites
  cost_eq : price Q = price R
  amplitude : ∀ p : ℝ, mass p Q.offsets = mass p R.offsets

namespace Same
variable {Q R T : Quad}

theorem refl (Q : Quad) : Same Q Q := ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem trans (h : Same Q R) (k : Same R T) : Same Q T :=
  ⟨h.number.trans k.number,h.radius_eq.trans k.radius_eq,h.cost_eq.trans k.cost_eq,
    fun p => (h.amplitude p).trans (k.amplitude p)⟩

theorem apply {δ l u : ℝ} (h : Same Q R) (bound : Between δ l u R) : Between δ l u Q := by
  simp only [Between,barrier,decay,testWeight,correction,h.radius_eq,h.cost_eq,h.amplitude]
  exact bound

end Same

variable {V : Set Site} {D : Pointed V} {a : Triple}

theorem opposite_zero (z : Triple) : turn (turn z) 0 = z 2-z 1 := by
  rw [turn₀,turn₁,turn₀,sub_sub_sub_cancel_right]
theorem opposite_one (z : Triple) : turn (turn z) 1 = 2*π-z 1 := by
  rw [turn₁,turn₂,turn₀,sub_sub_sub_cancel_right]
theorem opposite_two (z : Triple) : turn (turn z) 2 = 2*π-(z 1-z 0) := by
  rw [turn₂,turn₀]

theorem opposite_tags (h : Tagged D a) (tip : Corner (D.edge 0)) :
    Tagged (D.repoint (a 1)) (turn (turn a)) := by
  have x := (h.range 0).1
  have y := (h.range 2).2
  have z := h.first
  have w := h.next
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · change turn (turn a) 0 ∈ Ioo 0 (2*π)
      rw [opposite_zero]
      constructor <;> linarith
    · change turn (turn a) 1 ∈ Ioo 0 (2*π)
      rw [opposite_one]
      constructor <;> linarith
    change turn (turn a) 2 ∈ Ioo 0 (2*π)
    rw [opposite_two]
    constructor <;> linarith
  · intro i
    rw [D.repoint_edge]
    fin_cases i
    · change Corner (D.edge (a 1 + turn (turn a) 0))
      rw [opposite_zero,add_sub_cancel]
      exact h.corner 2
    · change Corner (D.edge (a 1 + turn (turn a) 1))
      rw [opposite_one,add_sub_cancel,show 2*π=0+2*π by ring,D.edge_periodic]
      exact tip
    change Corner (D.edge (a 1 + turn (turn a) 2))
    rw [opposite_two,show a 1 + (2*π-(a 1-a 0)) = a 0+2*π by ring,D.edge_periodic]
    exact h.corner 0
  · rw [opposite_zero,opposite_one]
    linarith
  rw [opposite_one,opposite_two]
  linarith

theorem offset_opposite {z : ℂ} (hz : z ∈ frontier (tileRegion V)) {a : ℝ}
    (ra : a ∈ Ioo 0 (2*π)) :
    (D.repoint a).offset z = if a < D.offset z then D.offset z-a else D.offset z-a+2*π := by
  have lo := D.offset_pos z
  have hi := D.offset_le z
  split_ifs with h
  · have mem : D.offset z-a ∈ Ioc 0 (2*π) := ⟨by linarith,by linarith [ra.1]⟩
    have eq := (D.repoint a).offset_edge mem
    rwa [D.repoint_edge,add_sub_cancel,D.edge_offset hz] at eq
  have mem : D.offset z-a+2*π ∈ Ioc 0 (2*π) := ⟨by linarith [ra.2],by linarith⟩
  have eq := (D.repoint a).offset_edge mem
  rwa [D.repoint_edge,← add_assoc,add_sub_cancel,D.edge_periodic,D.edge_offset hz] at eq

theorem opposite_contacts (dom : Domain V) (h : Tagged D a) (tip : Corner (D.edge 0)) :
    ((D.repoint (a 1)).quad dom (turn (turn a))).source = (D.quad dom a).target ∧
    ((D.repoint (a 1)).quad dom (turn (turn a))).target = (D.quad dom a).source := by
  have x := (h.range 0).1
  have y := (h.range 2).2
  have z := h.first
  have w := h.next
  constructor <;> ext i <;> simp only [Pointed.quad,mem_ofPred,opposite_zero,opposite_one,
      opposite_two,mem_Ioo] <;> apply exists_congr <;> intro j <;> apply and_congr_right <;>
      intro e <;> rw [offset_opposite e.mem (h.range 1)]
  · have lo := D.offset_pos (middle i j)
    split_ifs <;> constructor <;> intro a' <;> first | constructor <;> linarith | linarith
  have hi := D.offset_lt e.mem (tip.not_middle e.adj).symm
  have lo := D.offset_pos (middle i j)
  split_ifs <;> constructor <;> intro a' <;> first | constructor <;> linarith | linarith

theorem opposite {Q : Quad} (marked : MarkedQuad Q) :
    ∃ R : Quad, MarkedQuad R ∧ Same Q R ∧ R.offsets = turn (turn Q.offsets) := by
  obtain ⟨V,dom,D,a,tip,tag,rfl⟩ := marked
  let R := (D.repoint (a 1)).quad dom (turn (turn a))
  have start : Corner ((D.repoint (a 1)).edge 0) := by
    rw [D.repoint_edge,add_zero]
    exact tag.corner 1
  refine ⟨R,⟨V,dom,_,_,start,opposite_tags tag tip,rfl⟩,⟨rfl,rfl,?_,?_⟩,rfl⟩
  · obtain ⟨s,t⟩ := opposite_contacts dom tag tip
    have e : R.event = (D.quad dom a).event := by
      ext ω
      unfold R Quad.event
      rw [s,t]
      constructor <;> rintro ⟨x,hx,y,hy,path⟩ <;> exact ⟨y,hy,x,hx,walk_reverse path⟩
    rw [price,price,e]
  intro p
  change mass p a = mass p (turn (turn a))
  rw [mass_turn,mass_turn]

#print axioms opposite
end KiwiLean.R404.Triangular.PivotalAngle
