import KiwiLean.R404.Dec26PruneWindingPieces
/-! An actual winding may be recovered in the *whole* unbounded
geometric exterior. It still blocks the original blue wire: only the
true white constraints INSIDE the board matter. Inner wired holes
are forbidden on their literal clipped sites, even for boundary tips. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def fullWhite (D P Q:Rect)(k:ℕ)(ω:Config):Set Site:=
  D.sitesᶜ ∪ (openSites ω \ (core D P k ∪ core D Q k))

theorem whole_exterior_blocks_wire (D P Q:Rect)(k:ℕ){x y:Site}
    (hx:x∈core D P k)(hy:y∈core D Q k)(ω:Config):
    WindingEvent (fullWhite D P Q k ω) x y→¬wireRead D P Q k false ω:=by
  rintro ⟨a,p,ins,nonzero⟩ ⟨u,hu,v,hv,path⟩
  let A:=core D P k
  let B:=core D Q k
  let U:=(((D.sites∩{z|ω z=false})\(A∪B))∪B)∪A
  have asub:A⊆U:=subset_union_right
  have bsub:B⊆U:=subset_union_right.trans subset_union_left
  have link:Walk U x y:=((core_walk D P k hx hu).mono asub).trans
    (path.trans ((core_walk D Q k hv hy).mono bsub))
  have dis:Disjoint U (fullWhite D P Q k ω):=by
    apply disjoint_left.mpr
    intro z blue white
    rcases blue with (e|b)|a
    · rcases white with outside|raw
      · exact outside e.1.1
      exact Bool.false_ne_true (e.1.2.symm.trans raw.1)
    · exact white.elim (fun outside=>outside b.2) (fun raw=>raw.2 (Or.inr b))
    exact white.elim (fun outside=>outside a.2) (fun raw=>raw.2 (Or.inl a))
  exact nonzero (winding_vanishes_off_connector link dis p ins)

/-- If a hard road reaches a gate from outside the two enlarged cores,
a local cap of radius H about that actual contact avoids both softer
cores. No ambient smoothness or positive distance from the outer wall. -/
theorem grow_from_neighbor (P:Rect){k H:ℕ}{u v:Site}
    (near:latticeDist u v≤H)(soft:v∈(P.grow k).sites):
    u∈(P.grow (k+H)).sites:=by
  have bu:v∈(Rect.box u H).sites:=(Rect.box_sites u H).symm ▸ near
  obtain ⟨a,b⟩:=u
  obtain ⟨s,t⟩:=v
  change _≤s ∧ s≤_ ∧ _≤t ∧ t≤_ at bu soft
  change _≤a ∧ a≤_ ∧ _≤b ∧ b≤_
  dsimp only [Rect.box,Rect.grow] at bu soft ⊢
  omega

theorem cap_in_full_white (D P Q:Rect){k h r:ℕ}{c u:Site}(ω:Config)
    (hard:u∈D.sites \ (core D P (k+(r+h))∪core D Q (k+(r+h))))(near:u∈boxAround c r):
    boxAround c h ∩ openSites ω ⊆fullWhite D P Q k ω:=by
  intro v hv
  by_cases inside:v∈D.sites
  · right
    refine ⟨hv.2,?_⟩
    have d:latticeDist u v≤r+h:=by
      have m:=latticeDist_triangle u c v
      rw [latticeDist_comm u c] at m
      have uc:latticeDist c u≤r:=near
      have vc:latticeDist c v≤h:=hv.1
      omega
    rintro (a|b)
    · exact hard.2 (Or.inl ⟨grow_from_neighbor P d a.1,hard.1⟩)
    exact hard.2 (Or.inr ⟨grow_from_neighbor Q d b.1,hard.1⟩)
  exact Or.inl inside

#print axioms whole_exterior_blocks_wire
#print axioms cap_in_full_white
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

