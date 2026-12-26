import KiwiLean.R404.QuadArc

/-! A nonconstant label with only two changes cannot
break up inside the interval between its first and last points. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Arc
variable {V : Set Site} {X Y : Set ℂ} {D : Pointed V}

theorem Labels.interval (h : Labels V X Y) (off : D.edge 0 ∉ X) :
    ∃ a b, Ends D X Y a b := by
  obtain ⟨a,b,ap,bp,l,r,bound⟩ := h.bracket off
  obtain ⟨z,f,m,no⟩ := h.live
  let t := D.offset z
  have eq : D.edge t = z := D.edge_offset f
  have hit : D.edge t ∈ X := eq.symm ▸ m
  have inside := bound t ⟨(D.offset_pos _).le,D.offset_le _⟩ hit
  have strict : t ∈ Ioo a b := by
    refine ⟨inside.1.lt_of_ne ?_,inside.2.lt_of_ne ?_⟩
    · intro e; exact no (by rw [← eq,← e];exact l.2)
    intro e;exact no (by rw [← eq,e];exact r.2)
  have ab := strict.1.trans strict.2
  have inj := D.edge_inj (a:=a) (b:=b) (by linarith)
  refine ⟨a,b,ap,ab,bp,l,r,?_,bound⟩
  intro u hu
  suffices D.edge u ∉ Y from ⟨(h.cover (D.edge_mem _)).resolve_right this,this⟩
  intro hy
  obtain ⟨v,hv,x,y⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Ioo (a:=a) (b:=b)) _ _
    (h.left.preimage D.edge_cont) (h.right.preimage D.edge_cont)
    (fun s _ => h.cover (D.edge_mem s)) ⟨t,strict,hit⟩ ⟨u,hu,hy⟩
  have left := left_mem_Icc.mpr ab.le
  have right := right_mem_Icc.mpr ab.le
  have ne : D.edge a ≠ D.edge b := fun e => ab.ne (inj left right e)
  rcases h.two _ ⟨D.edge_mem a,l⟩ _ ⟨D.edge_mem b,r⟩ ne _ ⟨D.edge_mem v,x,y⟩ with e|e
  · exact hv.1.ne (inj left (Ioo_subset_Icc_self hv) e.symm)
  exact hv.2.ne (inj (Ioo_subset_Icc_self hv) right e)

theorem Ends.read {a b : ℝ} (h : Ends D X Y a b) {z : ℂ}
    (f : z ∈ frontier (tileRegion V)) (off : z ∉ X ∩ Y) :
    z ∈ X ↔ D.offset z ∈ Ioo a b := by
  have e := D.edge_offset f
  constructor
  · intro x
    have q := h.outer (D.offset z) ⟨(D.offset_pos _).le,D.offset_le _⟩ (by rwa [e])
    exact ⟨q.1.lt_of_ne (fun v => off (by rw [← e,← v];exact h.first)),
      q.2.lt_of_ne (fun v => off (by rw [← e,v];exact h.last))⟩
  intro mid
  exact e ▸ (h.between _ mid).1

#print axioms Labels.interval
end Arc

end
end KiwiLean.R404.Triangular.QuadLimit
