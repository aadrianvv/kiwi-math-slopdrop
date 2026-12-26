import KiwiLean.R404.QuadMarks

/-! Two closed boundary labels meet at at most two points.
When both labels occur exclusively somewhere, each label occupies
a single arc. The cut is taken in the other label. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Arc
variable {V : Set Site} {X Y : Set ℂ} {D : Pointed V}

structure Labels (V : Set Site) (X Y : Set ℂ) : Prop where
  left : IsClosed X
  right : IsClosed Y
  cover : frontier (tileRegion V) ⊆ X ∪ Y
  live : ∃ z ∈ frontier (tileRegion V), z ∈ X ∧ z ∉ Y
  two : ∀ a ∈ frontier (tileRegion V) ∩ (X ∩ Y),
    ∀ b ∈ frontier (tileRegion V) ∩ (X ∩ Y), a ≠ b →
    ∀ c ∈ frontier (tileRegion V) ∩ (X ∩ Y), c = a ∨ c = b

structure Ends (D : Pointed V) (X Y : Set ℂ) (a b : ℝ) : Prop where
  start : 0 < a
  order : a < b
  finish : b < 2*π
  first : D.edge a ∈ X ∩ Y
  last : D.edge b ∈ X ∩ Y
  between : ∀ t ∈ Ioo a b, D.edge t ∈ X ∧ D.edge t ∉ Y
  outer : ∀ t ∈ Icc 0 (2*π), D.edge t ∈ X → t ∈ Icc a b

theorem Labels.bracket (h : Labels V X Y) (off : D.edge 0 ∉ X) :
    ∃ a b, 0 < a ∧ b < 2*π ∧ D.edge a ∈ X ∩ Y ∧ D.edge b ∈ X ∩ Y ∧
      ∀ t ∈ Icc 0 (2*π), D.edge t ∈ X → t ∈ Icc a b := by
  let S := Icc 0 (2*π) ∩ D.edge ⁻¹' X
  have comp : IsCompact S := isCompact_Icc.inter_right (h.left.preimage D.edge_cont)
  obtain ⟨z,f,m,_⟩ := h.live
  have ne : S.Nonempty := ⟨D.offset z,⟨(D.offset_pos z).le,D.offset_le z⟩,by
    rw [mem_preimage,D.edge_offset f];exact m⟩
  obtain ⟨a,ma,low⟩ := comp.exists_isMinOn ne continuousOn_id
  obtain ⟨b,mb,high⟩ := comp.exists_isMaxOn ne continuousOn_id
  have outer (t) (r : t ∈ Icc 0 (2*π)) (e : D.edge t ∈ X) : t ∈ Icc a b :=
    ⟨low ⟨r,e⟩,high ⟨r,e⟩⟩
  have ap : 0 < a := ma.1.1.lt_of_ne (by rintro rfl;exact off ma.2)
  have last : D.edge (2*π) ∉ X := by simpa using
    (show D.edge (0+2*π) ∉ X by rw [D.edge_periodic];exact off)
  have bp : b < 2*π := mb.1.2.lt_of_ne (by rintro rfl;exact last mb.2)
  refine ⟨a,b,ap,bp,⟨ma.2,?_⟩,⟨mb.2,?_⟩,outer⟩
  · have maps : MapsTo D.edge (Ioo 0 a) Y := by
      intro t ht
      exact (h.cover (D.edge_mem t)).resolve_left fun e =>
        ht.2.not_ge (outer t ⟨ht.1.le,ht.2.le.trans ma.1.2⟩ e).1
    have cl := maps.closure D.edge_cont
    rw [closure_Ioo ap.ne,h.right.closure_eq] at cl
    exact cl (right_mem_Icc.mpr ap.le)
  have maps : MapsTo D.edge (Ioo b (2*π)) Y := by
    intro t ht
    exact (h.cover (D.edge_mem t)).resolve_left fun e =>
      ht.1.not_ge (outer t ⟨mb.1.1.trans ht.1.le,ht.2.le⟩ e).2
  have cl := maps.closure D.edge_cont
  rw [closure_Ioo bp.ne,h.right.closure_eq] at cl
  exact cl (left_mem_Icc.mpr bp.le)

#print axioms Labels.bracket
end Arc

end
end KiwiLean.R404.Triangular.QuadLimit
