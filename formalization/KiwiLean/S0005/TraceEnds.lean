import KiwiLean.S0005.Trace
import Mathlib.Topology.UnitInterval

/-! # The trace determines the terminal point for paths with simple cuts

A cut separating a small terminal piece from the starting point must be
crossed on the way to the piece. Leaving the piece would require a
second visit to the same cut point. -/
noncomputable section
namespace KiwiLean.S0005.Ends
open Set Metric
set_option autoImplicit false

abbrev PathSpace := C(unitInterval,ℂ)

def SimpleCuts (w : PathSpace) : Prop :=
  ∀ z, ¬ IsPreconnected (range w \ {z}) →
    ∀ t u, w t = z → w u = z → t = u

def TailCuts (w : PathSpace) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : Set ℂ, ∃ z : ℂ,
    IsClosed A ∧ IsClosed B ∧ range w = A ∪ B ∧ A ∩ B = {z} ∧
    w 0 ∈ A \ B ∧ w 1 ∈ B \ A ∧ B ⊆ ball (w 1) ε

theorem forced {w : PathSpace} (simple : SimpleCuts w) {A B : Set ℂ} {z : ℂ}
    (a : IsClosed A) (b : IsClosed B) (cover : range w = A ∪ B)
    (point : A ∩ B = {z}) (start : w 0 ∈ A \ B) (hit : (B \ A).Nonempty) :
    w 1 ∈ B := by
  obtain ⟨y,hy⟩ := hit
  obtain ⟨s,rfl⟩ := (show y ∈ range w by rw [cover]; exact Or.inr hy.1)
  have cut : ¬ IsPreconnected (range w \ {z}) := by
    intro h
    obtain ⟨x,⟨_,out⟩,inside⟩ := isPreconnected_closed_iff.mp h A B a b
      ((sdiff_subset).trans cover.le)
      ⟨w 0,⟨mem_range_self 0,fun h => start.2 (point.ge h).2⟩,start.1⟩
      ⟨w s,⟨mem_range_self s,fun h => hy.2 (point.ge h).1⟩,hy.1⟩
    exact out (point.le inside)
  by_contra last
  have final : w 1 ∈ A := (cover.le (mem_range_self 1)).resolve_right last
  have meet {u v : unitInterval} (_le : u ≤ v)
      (left : (w '' Icc u v ∩ A).Nonempty) (right : (w '' Icc u v ∩ B).Nonempty) :
      ∃ t ∈ Icc u v, w t = z := by
    obtain ⟨_,⟨t,ht,rfl⟩,h⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Icc.image w w.continuous.continuousOn) A B a b
      ((image_subset_range _ _).trans cover.le) left right
    exact ⟨t,ht,point.le h⟩
  have lo : (0:unitInterval) ≤ s := s.property.1
  have hi : s ≤ (1:unitInterval) := s.property.2
  obtain ⟨t,ht,et⟩ := meet lo ⟨_,⟨0,left_mem_Icc.mpr lo,rfl⟩,start.1⟩
    ⟨_,⟨s,right_mem_Icc.mpr lo,rfl⟩,hy.1⟩
  obtain ⟨u,hu,eu⟩ := meet hi ⟨_,⟨1,right_mem_Icc.mpr hi,rfl⟩,final⟩
    ⟨_,⟨s,left_mem_Icc.mpr hi,rfl⟩,hy.1⟩
  have htu := simple z cut _ _ et eu
  have hts : t = s := le_antisymm ht.2 (htu.symm ▸ hu.1)
  rw [hts] at et
  exact hy.2 (point.ge (mem_singleton_iff.mpr et)).1

theorem endpoint_unique {w v : PathSpace} (tail : TailCuts w) (simple : SimpleCuts v)
    (start : w 0 = v 0) (same : range w = range v) : v 1 = w 1 := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨A,B,z,a,b,c,p,u,t,h⟩ := tail ε pos
  rw [zero_add]
  exact (mem_ball.mp (h (forced simple a b (same.symm.trans c) p (start ▸ u) ⟨_,t⟩))).le

#print axioms endpoint_unique
end KiwiLean.S0005.Ends
