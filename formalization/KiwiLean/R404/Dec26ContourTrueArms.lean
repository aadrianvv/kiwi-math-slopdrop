import KiwiLean.R404.Dec26PruneWindingPieces
import KiwiLean.R404.Dec26EraseShortExcursion

/-! No probabilistic blindness at a boundary corner. Discard all small
components of the actual random field INSIDE the rectangular board
without changing the two-tip winding event, even after wiring the entire
deterministic exterior. Every remaining interior site genuinely has a
macroscopic arm in that original field, not just in the wired union. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def cluster (W:Set Site)(u:Site):Set Site:={v|Walk W u v}
def longPart (W:Set Site)(d:ℕ):Set Site:={u∈W|∃a∈cluster W u,∃b∈cluster W u,2*d<latticeDist a b}
private theorem cluster_equal {W:Set Site}{u v:Site}(p:Walk W u v):cluster W u=cluster W v:=by
  ext a
  exact ⟨fun h=>p.symm.trans h,fun h=>p.trans h⟩
theorem true_arm_of_long_part {W:Set Site}{d:ℕ}{u:Site}(h:u∈longPart W d):
    ∃v,d<latticeDist u v ∧ Walk W u v:=by
  obtain ⟨_,a,ac,b,bc,far⟩:=h
  by_cases fst:d<latticeDist u a
  · exact ⟨a,fst,ac⟩
  have t:=latticeDist_triangle a u b
  rw [latticeDist_comm a u] at t
  exact ⟨b,by omega,bc⟩

private theorem close_cluster {W:Set Site}{d:ℕ}{u:Site}(hu:u∈W)(small:u∉longPart W d):
    cluster W u ⊆boxAround u (2*d):=by
  intro z q
  change latticeDist u z≤2*d
  by_contra! h
  exact small ⟨hu,u,Walk.refl hu,z,q,h⟩

theorem winding_pruned_to_true_arms (D:Rect)(W:Set Site)(d:ℕ)
    (wide:4*(d:ℤ)<D.xhi-D.xlo)(tall:4*(d:ℤ)<D.yhi-D.ylo)
    {x y:Site}(hx:x∈D.sites)(hy:y∈D.sites)
    (near:∀u∈W,2*d<latticeDist u x ∧ 2*d<latticeDist u y):
    let C:=(D.grow 1).sites \ D.sites
    WindingEvent (C∪W) x y ↔ WindingEvent (C∪longPart W d) x y:=by
  let C:=(D.grow 1).sites \ D.sites
  let A:=C∪longPart W d
  let Good: Set Site→Prop:=fun T=>∃u∈W,u∉longPart W d ∧ T=cluster W u
  let piece:=fun T:Set Site=>if Good T then T else ∅
  let c:Site:=(D.xlo-1,D.ylo-1)
  have cs:c∈C:=by
    change (_≤_ ∧ _≤_ ∧ _≤_ ∧ _≤_) ∧ ¬(_≤_ ∧ _≤_ ∧ _≤_ ∧ _≤_)
    dsimp only [Rect.grow,c]
    omega
  have connected (u v:Site)(hu:u∈C)(hv:v∈C):Walk C u v:=
    whole_collar_connected D (hx.1.trans hx.2.1) (hx.2.2.1.trans hx.2.2.2) hu hv
  have core {u:Site}(us:u∈C∪W)(ua:u∉A):u∈W ∧ u∉longPart W d:=by
    exact ⟨us.elim (fun h=>False.elim (ua (Or.inl h))) id,fun h=>ua (Or.inr h)⟩
  apply prune_winding_pieces (C∪W) A C piece (cluster W) x y c cs subset_union_left
    (by intro z hz; exact hz.elim Or.inl (fun h=>Or.inr h.1)) (fun u hu v hv=>connected u v hu hv)
  · intro u us out
    obtain ⟨uw,short⟩:=core us out
    have good:Good (cluster W u):=⟨u,uw,short,rfl⟩
    rw [show piece (cluster W u)=cluster W u from ite_eq_left good]
    exact Walk.refl uw
  · intro u us v vs ua va e
    exact cluster_equal ((Walk.refl (core us ua).1).tail e (core vs va).1)
  · intro u us v va ua e
    rcases va with inC|long
    · exact inC
    obtain ⟨uw,short⟩:=core us ua
    have eq:=cluster_equal ((Walk.refl uw).tail e long.1)
    obtain ⟨_,a,ma,b,mb,far⟩:=long
    exact False.elim (short ⟨uw,a,eq.symm ▸ ma,b,eq.symm ▸ mb,far⟩)
  intro T
  by_cases good:Good T
  · obtain ⟨u,uw,isSmall,rfl⟩:=good
    let B:=Rect.box u (2*d)
    have ready:Good (cluster W u):=⟨u,uw,isSmall,rfl⟩
    rw [show piece (cluster W u)=cluster W u from ite_eq_left ready]
    have bx:B.xhi-B.xlo<D.xhi-D.xlo:=by dsimp only [B,Rect.box];push_cast; omega
    have by':B.yhi-B.ylo<D.yhi-D.ylo:=by dsimp only [B,Rect.box];push_cast; omega
    have offX:x∉B.sites:=by rw [show B.sites=boxAround u (2*d) from Rect.box_sites ..];exact not_le_of_gt (near u uw).1
    have offY:y∉B.sites:=by rw [show B.sites=boxAround u (2*d) from Rect.box_sites ..];exact not_le_of_gt (near u uw).2
    have blocks:cluster W u⊆B.sites:=by rw [show B.sites=boxAround u (2*d) from Rect.box_sites ..];exact close_cluster uw isSmall
    have connect:=room_minus_patch_connected D B bx by' ⟨hx,offX⟩ ⟨hy,offY⟩
    have avoid:Disjoint (D.sites \ B.sites) (C∪cluster W u):=
      disjoint_left.mpr fun _ h q=>q.elim (fun v=>v.2 h.1) (fun v=>h.2 (blocks v))
    rintro ⟨a,p,ins,nonzero⟩
    exact nonzero (winding_vanishes_off_connector connect avoid p ins)
  rw [show piece T=∅ from ite_eq_right good,union_empty]
  obtain ⟨g,gauge,_⟩:=exterior_wired_gauge D hx hy
  rintro ⟨a,p,ins,no⟩
  exact no ((gauge a a p ins).trans (sub_self ..))

#print axioms true_arm_of_long_part
#print axioms winding_pruned_to_true_arms
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
