import KiwiLean.R404.PivotalOpposition

/-! # The two complementary passages of a pivotal configuration

Both paths can be taken in the original configuration with the center
made available to both colors. Removing the center disconnects the
ends of each path, by opposition in the chart. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

variable {V A B : Set Site} {D : Pointed V} {ω : Config} {z : Triple}

def usable (V : Set Site) (ω : Config) (c : Bool) : Set Site :=
  {x | x ∈ V ∧ (x = 0 ∨ ω x = c)}

structure Passage (D : Pointed V) (ω : Config) (col : Bool) (a b c d : ℝ) : Prop where
  crosses : ∃ x y : Site, Walk (usable V ω col) x y ∧
    ¬Walk (usable V ω col \ {0}) x y ∧
    (∃ t ∈ Icc a b, D.edge t ∈ tile x) ∧ (∃ t ∈ Icc c d, D.edge t ∈ tile y)

private theorem flip_other {ι : Type} {x y : ι} (h : x ≠ y) (a : ι → Bool) :
    flipAt y a x = a x := by
  classical
  exact Function.update_of_ne h _ _

theorem flip_witnesses {E : Set Config} (piv : ω ∈ pivotal E 0) :
    ∃ ν κ : Config, ν ∈ E ∧ κ ∉ E ∧ (∀ x ≠ 0, ν x = ω x) ∧ ∀ x ≠ 0, κ x = ω x := by
  by_cases hit : ω ∈ E
  · exact ⟨ω,flipAt 0 ω,hit,fun e => piv ⟨fun _ => e,fun _ => hit⟩,
      fun _ _ => rfl,fun _ h => flip_other h _⟩
  have yes : flipAt 0 ω ∈ E := by
    by_contra no
    exact piv (iff_of_false hit no)
  exact ⟨flipAt 0 ω,ω,yes,hit,fun _ h => flip_other h _,fun _ _ => rfl⟩

theorem passages (dom : Domain V) (tip : Corner (D.edge 0)) (tag : Tagged D z)
    (piv : ω ∈ pivotal (D.quad dom z).event 0) :
    Passage D ω true 0 (z 0) (z 1) (z 2) ∧ Passage D ω false (z 0) (z 1) (z 2) (2*π) := by
  obtain ⟨ν,κ,⟨x,⟨i,e,hi⟩,y,⟨j,f,hj⟩,path⟩,miss,v,k⟩ := flip_witnesses piv
  obtain ⟨u,w,q,left,right⟩ := black_cross dom tip tag miss
  have p : Walk (usable V ω true) x y := by
    apply path.mono
    rintro a ⟨o,h⟩
    exact ⟨h,or_iff_not_imp_left.mpr fun ne => (v a ne).symm.trans o⟩
  have blk : Walk (usable V ω false) u w := by
    apply q.mono
    rintro a ⟨o,h⟩
    refine ⟨h,or_iff_not_imp_left.mpr ?_⟩
    intro ne
    rw [← k a ne]
    exact Bool.eq_false_iff.mpr o
  have exclude (a : Site) (wh : a ∈ usable V ω true) (bl : a ∈ usable V ω false) :
      a = 0 := by
    by_contra ne
    exact Bool.false_ne_true.symm ((wh.2.resolve_left ne).symm.trans (bl.2.resolve_left ne))
  refine ⟨⟨x,y,p,?_,⟨_,⟨(D.offset_pos _).le,hi.le⟩,by rw [D.edge_offset e.mem];exact middle_tile e.adj⟩,
    ⟨_,Ioo_subset_Icc_self hj,by rw [D.edge_offset f.mem];exact middle_tile f.adj⟩⟩,
    ⟨u,w,blk,?_,left,right⟩⟩
  · intro p'
    exact opposed (fun _ h => h.1.1) (fun _ h => h.1)
      (Set.disjoint_left.mpr fun a wh bl => wh.2 (exclude a wh.1 bl))
      e f hi hj p' ⟨u,w,blk,left,right⟩
  intro q'
  exact opposed (fun _ h => h.1) (fun _ h => h.1.1)
    (Set.disjoint_left.mpr fun a wh bl => bl.2 (exclude a wh bl.1))
    e f hi hj p ⟨u,w,q',left,right⟩

#print axioms passages
end KiwiLean.R404.Triangular.PivotalAngle
