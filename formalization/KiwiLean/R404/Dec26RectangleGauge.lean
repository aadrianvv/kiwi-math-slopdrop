import KiwiLean.R404.Dec26RectangleScan
import KiwiLean.R404.TriangularContourBoxes

/-! Any two rectangular winding charts differ by a *constant* on their
entire overlap. A signed seam charge thus needs one arbitrary geometric
reference point per incidence, not a cut according to the point heights. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set GPSPlane.Cutoff.Moment.Seam LatticeWalkGraph
open scoped Classical
noncomputable section

theorem graph_path_of_walk {U:Set Site}{a b:Site}(h:Walk U a b):
    ∃p:latticeWalkGraph.Walk a b, ∀z∈p.support,z∈U:=by
  obtain ⟨ha,steps⟩:=h
  induction steps with
  | refl => exact ⟨.nil,by simpa using ha⟩
  | @tail v b _ e ih =>
    obtain ⟨p,hp⟩:=ih
    let edge:latticeWalkGraph.Adj v b:=e.1
    refine ⟨p.append edge.toWalk,?_⟩
    intro z hz
    rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hz with old|last
    · exact hp z old
    rw [edge.support_toWalk] at last
    simp at last
    rcases last with rfl|rfl
    · exact hp _ p.end_mem_support
    exact e.2

private theorem overlap_walk (A B:Rect){a b:Site}
    (ha:a∈A.sites∩B.sites)(hb:b∈A.sites∩B.sites):
    Walk (A.sites∩B.sites) a b:=by
  let X:=Icc (max A.xlo B.xlo) (min A.xhi B.xhi)
  let Y:=Icc (max A.ylo B.ylo) (min A.yhi B.yhi)
  have cut:A.sites∩B.sites=X×ˢY:=by
    ext ⟨x,y⟩
    change ((_≤x ∧ x≤_ ∧ _≤y ∧ y≤_) ∧ (_≤x ∧ x≤_ ∧ _≤y ∧ y≤_)) ↔
      ((max A.xlo B.xlo≤x ∧ x≤min A.xhi B.xhi) ∧ (max A.ylo B.ylo≤y ∧ y≤min A.yhi B.yhi))
    simp only [max_le_iff,le_min_iff]
    tauto
  rw [cut] at ha hb ⊢
  exact (walk_integer_row ha.2 ha.1 hb.1).trans (walk_integer_column hb.1 ha.2 hb.2)

/-- The transition number A→B is independent of every microscopic
choice in their rectangular overlap, even when it straddles both tips'
heights. No phase cut varies with the mesh or with the configuration. -/
theorem transition_constant (A B:Rect)(x y:Site) (ax:x∉A.sites)(ay:y∉A.sites)
    (bx:x∉B.sites)(by':y∉B.sites){a b:Site}(ha:a∈A.sites∩B.sites)(hb:b∈A.sites∩B.sites):
    twoPhase A x y a-twoPhase B x y a = twoPhase A x y b-twoPhase B x y b:=by
  obtain ⟨q,hq⟩:=graph_path_of_walk (overlap_walk A B ha hb)
  have one:=signed_room_weight q A x y ax ay (fun z hz=>(hq z hz).1)
  have two:=signed_room_weight q B x y bx by' (fun z hz=>(hq z hz).2)
  omega

/-- Two consecutive measured legs can use different microscopic port
contacts. Their gauge-adjusted weights agree after a local splice. -/
theorem transport_between_ports {a b:Site}(p:latticeWalkGraph.Walk a b)(D A B:Rect)(x y:Site)
    (dx:x∉D.sites)(dy:y∉D.sites)(ax:x∉A.sites)(ay:y∉A.sites)(bx:x∉B.sites)(by':y∉B.sites)
    (room:∀z∈p.support,z∈D.sites)(ar:a∈A.sites)(br:b∈B.sites)
    {r s:Site}(refA:r∈D.sites∩A.sites)(refB:s∈D.sites∩B.sites):
    differenceScan p x y - (twoPhase B x y b-twoPhase A x y a) =
      (twoPhase D x y s-twoPhase B x y s) - (twoPhase D x y r-twoPhase A x y r):=by
  have mid:=signed_room_weight p D x y dx dy room
  have org:=transition_constant D A x y dx dy ax ay ⟨room _ p.start_mem_support,ar⟩ refA
  have dst:=transition_constant D B x y dx dy bx by' ⟨room _ p.end_mem_support,br⟩ refB
  omega

#print axioms transition_constant
#print axioms transport_between_ports
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
