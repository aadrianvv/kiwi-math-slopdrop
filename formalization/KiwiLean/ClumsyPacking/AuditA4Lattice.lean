import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

namespace KiwiLean.AuditA4

abbrev Point := ℤ×ℤ
abbrev Torus (N : ℕ) := ZMod N×ZMod N

def reducePoint (N : ℕ) : Point →+ Torus N where
  toFun x := ((x.1 : ZMod N),(x.2 : ZMod N))
  map_zero' := by simp
  map_add' x y := by ext <;> simp

def liftPoint {N : ℕ} (x : Torus N) : Point :=
  (x.1.valMinAbs,x.2.valMinAbs)

theorem reduce_lift {N : ℕ} (x : Torus N) :
    reducePoint N (liftPoint x)=x := by
  ext <;> simp [reducePoint,liftPoint,ZMod.coe_valMinAbs]

def InBox (R : ℤ) (x : Point) : Prop :=
  |x.1|≤R ∧ |x.2|≤R

theorem lift_reduce_box {N : ℕ} [NeZero N] {R : ℤ} {x : Point}
    (hN : 2*R < (N:ℤ)) (hx : InBox R x) :
    liftPoint (reducePoint N x)=x := by
  apply Prod.ext
  · apply (ZMod.valMinAbs_spec _ _).mpr
    change (x.1 : ZMod N)=x.1 ∧ -(N:ℤ)<x.1*2 ∧ x.1*2≤(N:ℤ)
    have H := abs_le.mp hx.1
    exact ⟨rfl,by omega,by omega⟩
  · apply (ZMod.valMinAbs_spec _ _).mpr
    change (x.2 : ZMod N)=x.2 ∧ -(N:ℤ)<x.2*2 ∧ x.2*2≤(N:ℤ)
    have H := abs_le.mp hx.2
    exact ⟨rfl,by omega,by omega⟩

theorem eq_of_reduce_eq_inBox {N : ℕ} [NeZero N] {R : ℤ} {x y : Point}
    (hN : 2*R < (N:ℤ)) (hx : InBox R x) (hy : InBox R y)
    (h : reducePoint N x=reducePoint N y) : x=y := by
  rw [← lift_reduce_box hN hx,← lift_reduce_box hN hy,h]

theorem inBox_sub {R S : ℤ} {x y : Point} (hx : InBox R x) (hy : InBox S y) :
    InBox (R+S) (x-y) := by
  constructor
  · change |x.1-y.1|≤R+S
    exact (abs_sub _ _).trans (add_le_add hx.1 hy.1)
  · change |x.2-y.2|≤R+S
    exact (abs_sub _ _).trans (add_le_add hx.2 hy.2)

def east : Point := (1,0)
def north : Point := (0,1)

def unitStep (u : Point) : Prop := u=east ∨ u=north ∨ u= -east ∨ u= -north

theorem unitStep_inBox {u : Point} (h : unitStep u) : InBox 1 u := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [InBox,east,north]

def height : Point →+ ℤ where
  toFun x := x.1+x.2
  map_zero' := by simp
  map_add' x y := by change x.1+y.1+(x.2+y.2)=x.1+x.2+(y.1+y.2); omega

theorem unitStep_height_ne_zero {u : Point} (h : unitStep u) : height u≠0 := by
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [height,east,north]

theorem positive_unitStep {a b : Point} (h : unitStep (b-a)) (hpos : height a<height b) :
    b-a=east ∨ b-a=north := by
  have H := map_sub height b a
  rcases h with he | hn | hw | hs
  · exact Or.inl he
  · exact Or.inr hn
  · rw [hw] at H
    norm_num [height,east] at H hpos
    omega
  · rw [hs] at H
    norm_num [height,north] at H hpos
    omega

theorem synchronized_height {N : ℕ} [NeZero N] (hN : 2<(N:ℤ)) {a a' b b' : Point}
    (ha : unitStep (a'-a)) (hb : unitStep (b'-b))
    (h : reducePoint N a'-reducePoint N a=reducePoint N b'-reducePoint N b)
    (hr : height a<height a') : height b<height b' := by
  have HE : a'-a=b'-b := eq_of_reduce_eq_inBox hN
    (unitStep_inBox ha) (unitStep_inBox hb) (by simpa only [map_sub] using h)
  have H := congrArg height HE
  rw [map_sub,map_sub] at H
  omega

#print axioms lift_reduce_box
#print axioms synchronized_height
end KiwiLean.AuditA4
