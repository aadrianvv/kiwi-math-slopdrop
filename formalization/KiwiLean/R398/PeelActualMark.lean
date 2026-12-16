import KiwiLean.R398.PeelNoWrap

/-!
# The true other mark in physical coordinates

For a short black arc, a retained white auxiliary vertex separates
the other mark from a whole turn. A swallowed other mark is replaced
by the left endpoint on the removed tile. These are order conditions:
no vanishing estimates on angular movements are used as hypotheses.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy Boundary
open scoped Topology
noncomputable section

structure MarkOrder {V W : Set Site} (D : Pointed V) (E : Pointed W)
    (p : Site) (x y b : ℝ) : Prop where
  white : x ≤ 1 → y+b ≤ 2*π
  left : x ≤ 1 → ∀ t ∈ Ioc (-π) π, D.physical E t ∈ tile p → -t ≤ y-D.step E
  other : (E.edge (-y) = D.edge (-x) ∧ D.edge (-x) ∉ tile p) ∨
    ∃ a : ℝ, x ≤ a ∧ a ≤ π ∧ D.edge (-a) ∈ tile p ∧ E.edge (-y) = D.edge (-a)

namespace Zoom

variable {V W : Set Site} {p : Site} {D : Pointed V} {E : Pointed W}
    {u δ : ℝ} (Z : Zoom D E p u δ)
include Z

theorem clockwise {a y : ℝ} (same : E.edge (-y) = D.edge (-a))
    (branch : |y-D.step E-a| ≤ 2*π-u) :
    |y-D.step E-a| ≤ u/4 ∧ Z.transition.F (ray (-(y-D.step E))) = ray (-a) := by
  have phys : D.physical E (-(y-D.step E)) = D.edge (-a) := by
    rw [show -(y-D.step E) = -y+D.step E by ring,D.join,same]
  have rev : |-(y-D.step E) - -a| = |y-D.step E-a| := by
    rw [show -(y-D.step E) - -a = -(y-D.step E-a) by ring,abs_neg]
  refine ⟨rev ▸ Z.retained phys (by rwa [rev]),?_⟩
  rw [Z.value]
  exact D.disk_value E phys

theorem other (small : u ≤ 1/100) {x y b : ℝ} (x0 : 0 ≤ x) (wide : 2*u ≤ 2*π-x)
    (yr : y ∈ Icc 0 (2*π)) (bp : 1/4 ≤ b) (order : MarkOrder D E p x y b) :
    Z.transition.Other x (y-D.step E) := by
  have side (low : x ≤ 1) : Z.transition.Before (y-D.step E) :=
    fun t mem hit => order.left low t mem (Z.on_tile hit)
  obtain ⟨sl,sr⟩ := abs_le.mp Z.signed
  rcases order.other with ⟨eq,far⟩|⟨a,le,cut,hit,eq⟩
  · have branch : |y-D.step E-x| ≤ 2*π-u := by
      rw [abs_le]
      refine ⟨by linarith only [yr.1,wide,sr,Z.pos],?_⟩
      rcases le_total x 1 with low|high
      · linarith only [order.white low,bp,x0,sl,small]
      · linarith only [yr.2,high,sl,small]
    obtain ⟨near,same⟩ := Z.clockwise eq branch
    refine ⟨by linarith only [near,Z.pos],Or.inl ⟨same,Z.outside ?_,side⟩⟩
    rwa [show -(y-D.step E) = -y+D.step E by ring,D.join,eq]
  · have ap := x0.trans le
    have low : a ≤ 2*Z.r := by
      have h := Z.toExchange.old_arc Z.diameter
        (show |-a| ≤ π by rwa [abs_neg,abs_of_nonneg ap]) hit
      rwa [abs_neg,abs_of_nonneg ap] at h
    have tiny : x ≤ 1 := by linarith only [le,low,Z.small]
    have branch : |y-D.step E-a| ≤ 2*π-u := by
      rw [abs_le]
      exact ⟨by linarith only [yr.1,cut,sr,two_le_pi,small],
        by linarith only [order.white tiny,bp,ap,sl,small]⟩
    obtain ⟨near,same⟩ := Z.clockwise eq branch
    obtain ⟨l,r⟩ := abs_le.mp near
    refine ⟨abs_le.mpr ⟨by linarith only [l,le,Z.pos],
      by linarith only [r,x0,low,Z.tiny.le,Z.pos]⟩,Or.inr ⟨?_,side tiny,a,le,?_,same⟩⟩
    · rw [abs_of_nonneg x0];linarith only [le,low,Z.tiny.le,Z.pos]
    · linarith only [near,Z.pos]

end Zoom
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
