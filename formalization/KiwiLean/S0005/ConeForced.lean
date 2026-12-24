import KiwiLean.S0005.ConeSeparate
import KiwiLean.S0005.CutRecord

/-! # A terminal piece in a wedge forces the endpoint

A path entering and leaving the piece has a last visit to the junction
before an interior observation and a first visit after it. Between these
visits the path stays in the wedge, an almost surely forbidden excursion. -/
noncomputable section
namespace KiwiLean.S0005.Ends
open Set MeasureTheory Metric
set_option autoImplicit false

theorem no_pocket {ν : Measure PathSpace} [IsProbabilityMeasure ν]
    (h : Brownian ν readPath) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᵐ w ∂ν, NoPocket K w :=
  pocket_null h (fun _ hw _ hx => Cut.record_null hw hx hk) hk

def ConeTail (K : ℝ) (w : PathSpace) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : Set ℂ, ∃ z : ℂ,
    IsClosed A ∧ IsClosed B ∧ range w = A ∪ B ∧ A ∩ B = {z} ∧
    w 0 ∈ A \ B ∧ w 1 ∈ B \ A ∧ B ⊆ ball (w 1) ε ∧ ∀ x ∈ B, wedge K (x-z)

variable {K : ℝ} {w v : PathSpace}

theorem cone_forced (safe : NoPocket K w) {A B : Set ℂ} {z : ℂ}
    (a : IsClosed A) (b : IsClosed B) (cover : range w = A ∪ B)
    (point : A ∩ B = {z}) (start : w 0 ∈ A \ B) (hit : (B \ A).Nonempty)
    (cone : ∀ x ∈ B, wedge K (x-z)) : w 1 ∈ B := by
  obtain ⟨y,hy⟩ := hit
  obtain ⟨s,rfl⟩ := (show y ∈ range w by rw [cover]; exact Or.inr hy.1)
  by_contra last
  have final : w 1 ∈ A := (cover.le (mem_range_self 1)).resolve_right last
  have meet {u v : unitInterval} (o : u ≤ v)
      (left : (w '' Icc u v ∩ A).Nonempty) (right : (w '' Icc u v ∩ B).Nonempty) :
      ∃ t ∈ Icc u v, w t = z := by
    obtain ⟨_,⟨t,ht,rfl⟩,h⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Icc.image w w.continuous.continuousOn) A B a b
      ((image_subset_range _ _).trans cover.le) left right
    exact ⟨t,ht,point.le h⟩
  let Z := w ⁻¹' ({z} : Set ℂ)
  have f : IsClosed Z := isClosed_singleton.preimage w.continuous
  have lo : (0:unitInterval) ≤ s := s.2.1
  have hi : s ≤ (1:unitInterval) := s.2.2
  obtain ⟨x,hx,ex⟩ := meet lo ⟨_,⟨0,left_mem_Icc.mpr lo,rfl⟩,start.1⟩
    ⟨_,⟨s,right_mem_Icc.mpr lo,rfl⟩,hy.1⟩
  obtain ⟨y,hy',ey⟩ := meet hi ⟨_,⟨1,right_mem_Icc.mpr hi,rfl⟩,final⟩
    ⟨_,⟨s,left_mem_Icc.mpr hi,rfl⟩,hy.1⟩
  obtain ⟨l,⟨ls,el⟩,ml⟩ := (isClosed_Iic.inter f).isCompact.exists_isMaxOn
    (show (Iic s ∩ Z).Nonempty from ⟨x,hx.2,ex⟩) continuousOn_id
  obtain ⟨r,⟨sr,er⟩,mr⟩ := (isClosed_Ici.inter f).isCompact.exists_isMinOn
    (show (Ici s ∩ Z).Nonempty from ⟨y,hy'.1,ey⟩) continuousOn_id
  change w l = z at el
  change w r = z at er
  have lt : l < s := lt_of_le_of_ne ls fun e =>
    hy.2 (point.ge (show w s = z by rwa [← e])).1
  apply safe l r l.2.1 (lt.trans_le sr) r.2.2
  have read (u : unitInterval) : readPath u w = w u := by simp [readPath]
  refine ⟨by rw [read,read,el,er],?_⟩
  intro t ht
  let j : unitInterval := ⟨t,l.2.1.trans ht.1,ht.2.trans r.2.2⟩
  change wedge K (readPath j w - readPath l w)
  rw [read,read,el]
  apply cone
  by_contra out
  have inA := (cover.le (mem_range_self j)).resolve_right out
  have neq : w j ≠ z := fun eq => out (point.ge eq).2
  rcases le_total j s with le | le
  · obtain ⟨u,hu,e⟩ := meet le ⟨_,⟨j,left_mem_Icc.mpr le,rfl⟩,inA⟩
      ⟨_,⟨s,right_mem_Icc.mpr le,rfl⟩,hy.1⟩
    have ul : u ≤ l := ml ⟨hu.2,e⟩
    exact neq ((congrArg w (le_antisymm hu.1 (ul.trans ht.1))).trans e)
  obtain ⟨u,hu,e⟩ := meet le ⟨_,⟨j,right_mem_Icc.mpr le,rfl⟩,inA⟩
    ⟨_,⟨s,left_mem_Icc.mpr le,rfl⟩,hy.1⟩
  have ru : r ≤ u := mr ⟨hu.1,e⟩
  exact neq ((congrArg w (le_antisymm (le_trans (show j ≤ r from ht.2) ru) hu.2)).trans e)

theorem cone_unique (tail : ConeTail K w) (safe : NoPocket K v)
    (start : w 0 = v 0) (same : range w = range v) : v 1 = w 1 := by
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε pos
  obtain ⟨A,B,z,a,b,c,p,u,t,h,g⟩ := tail ε pos
  rw [zero_add]
  exact (mem_ball.mp (h (cone_forced safe a b (same.symm.trans c) p (start ▸ u) ⟨_,t⟩ g))).le

#print axioms no_pocket
#print axioms cone_unique
end KiwiLean.S0005.Ends
