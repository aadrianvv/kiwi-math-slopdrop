import KiwiLean.R398.PeelPainting

/-!
# Actual four-vertex quadrilaterals

The first mark is the tip. The remaining three are ordered vertices.
Source and target sites are exactly the inside neighbors of the
boundary edges on the corresponding open intervals of the turn.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure Tagged {V : Set Site} (D : Pointed V) (a : Triple) : Prop where
  range : ∀ k, a k ∈ Ioo 0 (2*π)
  corner : ∀ k, Corner (D.edge (a k))
  first : a 0 < a 1
  next : a 1 < a 2

def Pointed.quad {V : Set Site} (D : Pointed V) (dom : Domain V) (a : Triple) : Quad where
  sites := V
  domain := dom
  source := {x | ∃ y, Exposed V x y ∧ D.offset (middle x y) < a 0}
  target := {x | ∃ y, Exposed V x y ∧ D.offset (middle x y) ∈ Ioo (a 1) (a 2)}
  offsets := a

theorem triple_bound {a b : Triple} (near : ‖a-b‖ ≤ 1/8) (k : Fin 3) : |a k-b k| ≤ 1/8 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (a-b) k).trans near

theorem first_low {a : Triple} (near : ‖a-Cardy.regular‖ ≤ 1/8)
    {L : ℝ} (low : 2*π-L ≤ 1) : a 0 < L := by
  have cmp : a 0 - π/2 ≤ 1/8 := (abs_le.mp (triple_bound near 0)).2
  linarith only [cmp,low,two_le_pi]

namespace Pointed

variable {V : Set Site} (D : Pointed V)

theorem choose_marks (dom : Domain V) {r : ℝ} (mesh : D.Mesh r) (rp : 0 < r)
    (tiny : r ≤ 1/100) (b : Triple) (middle : Central b)
    (spaces : 1/2 ≤ b 1-b 0 ∧ 1/2 ≤ b 2-b 1) :
    ∃ a : Triple, Tagged D a ∧ D.Pins a b := by
  choose a mem corner hit using fun k => D.corner_near dom (b k)
  have pins : D.Pins a b := fun k => ⟨Ioc_subset_Icc_self (mem k),hit k⟩
  have near : ‖a-b‖ ≤ 1/8 := (D.pins_near mesh rp tiny pins middle).trans (by linarith only [tiny])
  refine ⟨a,⟨?_,corner,?_,?_⟩,pins⟩
  · intro k
    obtain ⟨l,h⟩ := le_min_iff.mp (central_near middle near k)
    constructor <;> linarith only [l,h]
  · linarith only [spaces.1,(abs_le.mp (triple_bound near 0)).2,(abs_le.mp (triple_bound near 1)).1]
  · linarith only [spaces.2,(abs_le.mp (triple_bound near 1)).2,(abs_le.mp (triple_bound near 2)).1]

theorem choose_pair (dom : Domain V) {r : ℝ} (mesh : D.Mesh r) (rp : 0 < r)
    (tiny : r ≤ 1/100) :
    ∃ a b : Triple, Tagged D a ∧ Tagged D b ∧ D.Pins a Cardy.regular ∧ D.Pins b skew := by
  obtain ⟨a,tagA,pinA⟩ := D.choose_marks dom mesh rp tiny Cardy.regular regular_central
    (by simp [Cardy.regular]; constructor <;> linarith only [two_le_pi])
  obtain ⟨b,tagB,pinB⟩ := D.choose_marks dom mesh rp tiny skew skew_central
    (by simp [skew]; constructor <;> linarith only [two_le_pi])
  exact ⟨a,b,tagA,tagB,pinA,pinB⟩

end Pointed

namespace Splice

variable {V : Set Site} {p : Site} {D : Pointed V} {G : Gap D p} (S : Splice G)

def move_marks (c : Bool) (a : Triple) : Triple := fun k => S.carry c (a k)

theorem tags (c : Bool) {a : Triple} (tag : Tagged D a)
    (mid : ∀ k, 1/2 ≤ distEnd (a k)) : Tagged (G.next c) (S.move_marks c a) := by
  have keep (k : Fin 3) := S.central (mid k)
  refine ⟨fun k => S.carry_range c (keep k),fun k => ?_,
    S.carry_mono c (keep 0) (keep 1) tag.first,S.carry_mono c (keep 1) (keep 2) tag.next⟩
  rw [move_marks,S.carry_same c (keep k)]
  exact tag.corner k

theorem marks_survive (c : Bool) {a : Triple} (mid : ∀ k, 1/2 ≤ distEnd (a k))
    (k : Fin 3) : S.move_marks c a k ∈ Icc 0 (2*π) ∧
      (G.next c).edge (S.move_marks c a k) = D.edge (a k) :=
  ⟨Ioo_subset_Icc_self (S.carry_range c (S.central (mid k))),S.carry_same c (S.central (mid k))⟩

end Splice
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
