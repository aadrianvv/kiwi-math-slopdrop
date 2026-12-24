import KiwiLean.R404.PivotalRepoint

/-! # Reversal of the cyclic angular data -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
open scoped Topology ComplexConjugate

def back (z : Triple) : Triple := ![2*π-z 2,2*π-z 1,2*π-z 0]

theorem back₀ (z : Triple) : back z 0 = 2*π-z 2 := rfl
theorem back₁ (z : Triple) : back z 1 = 2*π-z 1 := rfl
theorem back₂ (z : Triple) : back z 2 = 2*π-z 0 := rfl

theorem mass_back (p : ℝ) (z : Triple) : mass p (back z) = mass p z := by
  simp only [mass,logMass,logChord,back₀,back₁,back₂,sub_sub_sub_cancel_left,chord_turn]
  ring_nf

theorem k_back (z : Triple) : k (back z) = -k z := by
  change (slope (back z 0)+slope (back z 1)+slope (back z 2))/6 =
    -((slope (z 0)+slope (z 1)+slope (z 2))/6)
  rw [back₀,back₁,back₂,slope_turn,slope_turn,slope_turn]
  ring

theorem back_turn (z : Triple) : turn (back (turn z)) = back z := by
  ext i
  fin_cases i <;> simp [turn,back] <;> ring

theorem maximal_back {z : Triple} (h : maximal z) : maximal (back z) := by
  have swap : turn (back z) = back (turn (turn (turn z))) := by
    simpa only [turn_four] using back_turn (turn (turn (turn z)))
  rw [maximal,swap,back_turn,back_turn,k_back,k_back,k_back,k_back]
  simp only [neg_sq]
  exact ⟨h.2.2,h.2.1,h.1⟩

variable {V : Set Site}

def mirrorChart (D : Pointed V) : Pointed (reflected V) :=
  ⟨reflectedMap D.toDiskMap,conj D.d,by simpa using D.unit⟩

theorem mirror_edge (D : Pointed V) (x : ℝ) :
    (mirrorChart D).edge x = conj (D.edge (-x)) := by
  change conj (D.map (conj (conj D.d * direction x))) =
    conj (D.map (D.d * direction (-x)))
  rw [map_mul,starRingEnd_self_apply]
  have e : conj (direction x) = direction (-x) := by
    rw [formula,formula,← Complex.exp_conj]
    simp
  rw [e]

def reverseChart (D : Pointed V) (x : ℝ) := mirrorChart (D.repoint x)

theorem reverse_edge (D : Pointed V) (x t : ℝ) :
    (reverseChart D x).edge t = conj (D.edge (x-t)) := by
  rw [reverseChart,mirror_edge,D.repoint_edge,sub_eq_add_neg]

theorem offset_reverse {D : Pointed V} {z : ℂ} (hz : z ∈ frontier (tileRegion V)) {a : ℝ}
    (ra : a ∈ Ioo 0 (2*π)) :
    (reverseChart D a).offset (conj z) =
    if D.offset z < a then a-D.offset z else a-D.offset z+2*π := by
  have lo := D.offset_pos z
  have hi := D.offset_le z
  split_ifs with h
  · have mem : a-D.offset z ∈ Ioc 0 (2*π) := ⟨by linarith,by linarith [ra.2]⟩
    have eq := (reverseChart D a).offset_edge mem
    rwa [reverse_edge,sub_sub_cancel,D.edge_offset hz] at eq
  have mem : a-D.offset z+2*π ∈ Ioc 0 (2*π) := ⟨by linarith [ra.1],by linarith⟩
  have eq := (reverseChart D a).offset_edge mem
  rw [reverse_edge,← D.edge_periodic (a - _),show a-(a-D.offset z+2*π)+2*π = D.offset z by ring,
    D.edge_offset hz] at eq
  exact eq

theorem turn_tags {D : Pointed V} {a : Triple} (tag : Tagged D a)
    (tip : Corner (D.edge 0)) : Tagged (D.repoint (a 0)) (turn a) := by
  have x := (tag.range 0).1
  have y := (tag.range 2).2
  have z := tag.first
  have w := tag.next
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [turn] <;> constructor <;> linarith
  · intro i
    rw [D.repoint_edge]
    fin_cases i
    · change Corner (D.edge (a 0+turn a 0))
      rw [turn₀,add_sub_cancel]
      exact tag.corner 1
    · change Corner (D.edge (a 0+turn a 1))
      rw [turn₁,add_sub_cancel]
      exact tag.corner 2
    change Corner (D.edge (a 0+turn a 2))
    rw [turn₂,add_sub_cancel,show 2*π=0+2*π by ring,D.edge_periodic]
    exact tip
  · rw [turn₀,turn₁]
    linarith
  rw [turn₁,turn₂]
  linarith

theorem back_tags {D : Pointed V} {a : Triple} (tag : Tagged D a) :
    Tagged (mirrorChart D) (back a) := by
  have x := (tag.range 0).1
  have y := (tag.range 2).2
  have z := tag.first
  have w := tag.next
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [back] <;> constructor <;> linarith
  · intro i
    have eq (s : ℝ) : (mirrorChart D).edge (2*π-s) = conj (D.edge s) := by
      rw [mirror_edge,← D.edge_periodic,show -(2*π-s)+2*π = s by ring]
    fin_cases i
    · change Corner ((mirrorChart D).edge (back a 0))
      rw [back₀,eq]
      exact mirror_corner (tag.corner 2)
    · change Corner ((mirrorChart D).edge (back a 1))
      rw [back₁,eq]
      exact mirror_corner (tag.corner 1)
    change Corner ((mirrorChart D).edge (back a 2))
    rw [back₂,eq]
    exact mirror_corner (tag.corner 0)
  · rw [back₀,back₁]
    linarith
  rw [back₁,back₂]
  linarith

#print axioms maximal_back
#print axioms offset_reverse
#print axioms turn_tags
#print axioms back_tags
end KiwiLean.R404.Triangular.PivotalAngle
