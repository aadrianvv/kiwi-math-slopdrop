import KiwiLean.R404.RingRimRoomShadow
import KiwiLean.R398.KSHexDomains
/-! # Hole-filled finite observation rooms use the original lattice and the original bank
The observation region may touch the outside of its ambient domain. All bounded
components of the complementary lattice sites are filled without altering the
exposed midpoint bank on any protected subregion. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404.Triangular

def plainEscapeToInfinity (S:Set Site) (x:Site) : Prop :=
  ∀R:ℝ,∃y,Walk Sᶜ x y ∧ R<euclideanRadius y
def roomHull (S:Set Site) : Set Site := {x | ¬ plainEscapeToInfinity S x}
theorem source_subset_roomHull (S:Set Site) : S⊆roomHull S := by
  intro x hx esc
  obtain ⟨_,p,_⟩:=esc 0
  exact p.1 hx
theorem roomHull_inside {S V:Set Site} (dom:Domain V) (incl:S⊆V) : roomHull S⊆V := by
  intro x hx
  by_contra outside
  apply hx
  intro R
  obtain ⟨y,p,far⟩:=dom.2.2.2 _ outside R
  exact ⟨y,p.mono (compl_subset_compl.mpr incl),far⟩
theorem escape_along_walk {S:Set Site} {x y:Site} (p:Walk Sᶜ x y) (esc:plainEscapeToInfinity S y):
    plainEscapeToInfinity S x:=by
  intro R
  obtain ⟨v,q,far⟩:=esc R
  exact ⟨v,p.trans q,far⟩
theorem hull_no_holes (S:Set Site) {x:Site} (o:x∉roomHull S) :
    ∀R:ℝ,∃y,Walk (roomHull S)ᶜ x y ∧ R<euclideanRadius y:=by
  have act:plainEscapeToInfinity S x:=of_not_not o
  intro R
  obtain ⟨y,p,far⟩:=act R
  exact ⟨y,(p.restrict_of_component (V:=(roomHull S)ᶜ)
    (fun _ q bad=>bad (escape_along_walk q.symm act))).mono inter_subset_right,far⟩
theorem roomHull_walk {S:Set Site} (joined:∀a∈S,∀b∈S,Walk S a b) {z:Site} (zs:z∈S)
    {x:Site} (hx:x∈roomHull S) : Walk (roomHull S) x z := by
  have sub:=source_subset_roomHull S
  by_cases xs:x∈S
  · exact (joined x xs z zs).mono sub
  by_contra miss
  have visit (u:Site) (p:Walk Set.univ x u) : Walk Sᶜ x u := by
    obtain ⟨_,q⟩:=p
    induction q with
    | refl => exact Walk.refl xs
    | @tail a b q edge path =>
      by_cases hit:b∈S
      · exfalso
        have room:Walk (roomHull S) x a := (path.restrict_of_component
          (V:=roomHull S) (fun _ r esc=>hx (escape_along_walk r esc))).mono inter_subset_right
        exact miss ((room.tail edge.1 (sub hit)).trans ((joined b hit z zs).mono sub))
      exact path.tail edge.1 hit
  exact (Walk.target_mem (visit z (KS.Hex.walk_all ..))) zs

theorem true_room_domain {V:Set Site} (dom:Domain V) {K:Set ℂ} (cover:K⊆unionTiles V)
    (connected:IsPreconnected K) {c:Site} (anchor:c∈roomShadow V K) :
    let W:=roomHull (roomShadow V K)
    W.Finite ∧ c∈W ∧ (∀x∈W,Walk W c x) ∧ (∀x∉W,∀R:ℝ,∃y,Walk Wᶜ x y ∧ R<euclideanRadius y) ∧
      ∀A⊆K,roomBank W A=roomBank V A := by
  let S:=roomShadow V K
  have sub:=source_subset_roomHull S
  have inside:=roomHull_inside dom (show S⊆V from inter_subset_left)
  refine ⟨dom.1.subset inside,sub anchor,?_,fun _ h=>hull_no_holes S h,fun _ h=>reusable_room_bank sub inside h⟩
  intro x wx
  exact (roomHull_walk (fun _ ha _ hb=>room_shadow_walk cover connected ha hb) anchor wx).symm
#print axioms true_room_domain
end KiwiLean.R398.Arm.Transform.Stop.Peel
