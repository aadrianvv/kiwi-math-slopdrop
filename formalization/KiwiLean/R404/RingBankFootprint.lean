import KiwiLean.R398.PeelMarks
import KiwiLean.R404.RingBankInterior

/-! # The exposed bank tiles have the right marked boundary arc

All points of the arc except an explicitly shrinking angular collar
are covered by the actual source-bank tiles. Every point in every such
tile is within the true normalized mesh of that arc, uniformly also
when the physical domain has narrow necks or deep fjords. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric Real Cardy Boundary KiwiLean.R404.Triangular

def openArcBank {V : Set Site} (D : Pointed V) (a b : ℝ) :=
  {x : Site | ∃ y, Exposed V x y ∧ D.offset (middle x y) ∈ Ioo a b}

theorem quad_banks {V : Set Site} (D : Pointed V) (dom : Domain V) (a : Triple) :
    (D.quad dom a).source = D.openArcBank 0 (a 0) ∧ (D.quad dom a).target = D.openArcBank (a 1) (a 2) := by
  refine ⟨?_,rfl⟩
  ext x
  constructor
  · rintro ⟨y,e,h⟩
    exact ⟨y,e,D.offset_pos _,h⟩
  rintro ⟨y,e,h⟩
  exact ⟨y,e,h.2⟩

theorem bank_tile_footprint {V : Set Site} (D : Pointed V) {r a b : ℝ}
    (rp : 0 < r) (mesh : D.Mesh r) (ap : 0 ≤ a) (bt : b ≤ 2*π) :
    (∀ t ∈ Ioo (a+8*r) (b-8*r), direction t ∈ D.relative '' unionTiles (D.openArcBank a b)) ∧
    (∀ w ∈ D.relative '' unionTiles (D.openArcBank a b),
      ∃ t ∈ Ioo a b, dist w (direction t) ≤ r) := by
  constructor
  · intro t h
    have border := D.edge_mem t
    rw [frontier_tiles] at border
    obtain ⟨x,hx,hit⟩ := mem_union.mp border.1
    obtain ⟨y,hy,meet⟩ := mem_union.mp border.2
    have e : Exposed V x y := ⟨hx,hy,(touching hit meet).resolve_left (fun eq => hy (eq ▸ hx))⟩
    let u := D.offset (middle x y)
    have pin : D.edge u = middle x y := D.edge_offset e.mem
    have cap := mesh x hx (D.edge u) (pin.symm ▸ middle_tile e.adj) _ hit
    rw [D.edge_dist] at cap
    have inside := KiwiLean.R404.RingTransfer.bank_interior rp ap bt h.1 h.2
      (D.offset_pos (middle x y)) (D.offset_le (middle x y))
      (fun br => no_wrap (u:=8*r) (by positivity) br (by linarith only [cap]))
    exact ⟨D.edge t,mem_union.mpr ⟨x,⟨y,e,inside⟩,hit⟩,D.relative_edge t⟩
  rintro _ ⟨z,hit,rfl⟩
  obtain ⟨x,⟨y,e,off⟩,tilez⟩ := mem_union.mp hit
  refine ⟨_,off,?_⟩
  rw [← D.relative_edge (D.offset (middle x y)),D.edge_offset e.mem,D.relative_dist]
  exact mesh x e.inside _ tilez _ (middle_tile e.adj)

#print axioms quad_banks
#print axioms bank_tile_footprint
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

