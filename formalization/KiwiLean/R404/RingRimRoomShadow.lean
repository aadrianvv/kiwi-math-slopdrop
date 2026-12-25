import KiwiLean.R404.RingWholeHexShadow
import KiwiLean.R398.PeelMidTransport
/-! # Exact inheritance of exposed edges on a boundary-attached observation room
Whenever the midpoint of a physical lattice edge lies in the prescribed closed room,
filling all room-touching hexes and then any subset of the native holes neither
removes nor creates an exposed edge there. The statement even includes corners. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404.Triangular

def roomShadow (V:Set Site) (K:Set ℂ) := V∩wholeShadow K
theorem room_shadow_walk {V:Set Site} {K:Set ℂ} (cover:K⊆unionTiles V)
    (connected:IsPreconnected K) {p q:Site} (hp:p∈roomShadow V K) (hq:q∈roomShadow V K) :
    Walk (roomShadow V K) p q := by
  let S:=roomShadow V K
  let A:={x|Walk S p x}
  let B:=S\ A
  by_contra off
  have cov:K⊆unionTiles A∪unionTiles B:=by
    intro z hz
    obtain ⟨x,vx,hit⟩:=mem_union.mp (cover hz)
    by_cases a:x∈A
    · exact .inl (mem_union.mpr ⟨x,a,hit⟩)
    exact .inr (mem_union.mpr ⟨x,⟨⟨vx,⟨z,hz,hit⟩⟩,a⟩,hit⟩)
  obtain ⟨u,hu,up⟩:=hp.2
  obtain ⟨v,hv,vq⟩:=hq.2
  obtain ⟨z,_,za,zb⟩:=isPreconnected_closed_iff.mp connected _ _ (closed_all A) (closed_all B) cov
    ⟨u,hu,mem_union.mpr ⟨p,Walk.refl hp,up⟩⟩ ⟨v,hv,mem_union.mpr ⟨q,⟨hq,off⟩,vq⟩⟩
  obtain ⟨i,hi,zi⟩:=mem_union.mp za
  obtain ⟨j,hj,zj⟩:=mem_union.mp zb
  apply hj.2
  rcases touching zi zj with eq|e
  · exact eq ▸ hi
  exact Walk.tail hi e hj.1

theorem exposed_room_middle {V W:Set Site} {K:Set ℂ} (base:roomShadow V K⊆W) (inside:W⊆V)
    {x y:Site} (hit:middle x y∈K) : Exposed W x y ↔ Exposed V x y := by
  constructor
  · intro e
    refine ⟨inside e.inside,fun vy=>e.outside (base ⟨vy,_,hit,?_⟩),e.adj⟩
    rw [middle_swap];exact middle_tile (adjacent_symm e.adj)
  intro e
  exact ⟨base ⟨e.inside,_,hit,middle_tile e.adj⟩,fun wy=>e.outside (inside wy),e.adj⟩
def roomBank (V:Set Site) (A:Set ℂ) := {x:Site|∃y,Exposed V x y ∧ middle x y∈A}
theorem reusable_room_bank {V W:Set Site} {K A:Set ℂ} (base:roomShadow V K⊆W) (inside:W⊆V)
    (safe:A⊆K) : roomBank W A=roomBank V A := by
  ext x
  exact exists_congr fun y=>⟨fun h=>⟨(exposed_room_middle base inside (safe h.2)).mp h.1,h.2⟩,
    fun h=>⟨(exposed_room_middle base inside (safe h.2)).mpr h.1,h.2⟩⟩
#print axioms room_shadow_walk
#print axioms reusable_room_bank
end KiwiLean.R398.Arm.Transform.Stop.Peel
