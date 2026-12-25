import KiwiLean.R404.Dec25CorridorSeamOracle

/-! Positive-read sewing for nonparallel rooms. The transition rule is
needed only at vertices on a real source--sink walk. Thus a diagonal
step across a re-entrant vertex can be removed at a single corner price;
no fictitious lattice symmetry or common representative is used. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Relation
variable {I:Type*}

private def roomPosition (W:Bool→Set Site) (P:Set Site) (a:Site)
    (patch:I→Set Site)(side:I→Bool)(b:Bool)(x:Site):Prop :=
  Walk (W b) a x ∨ ∃j,side j = !b ∧ Reach W P patch side j ∧
    ∃v∈patch j,Walk (W b) v x

private theorem append_position {W:Bool→Set Site}{P:Set Site}{a x y:Site}
    {patch:I→Set Site}{side:I→Bool}{b:Bool}(pos:roomPosition W P a patch side b x)
    (e:adjacent x y)(m:y∈W b):roomPosition W P a patch side b y:=by
  rcases pos with p|⟨j,s,r,v,vp,q⟩
  · exact .inl (p.tail e m)
  · exact .inr ⟨j,s,r,v,vp,q.tail e m⟩

private theorem exit_position {W:Bool→Set Site}{P:Set Site}{a x y:Site}
    {patch:I→Set Site}{side:I→Bool}{b:Bool}(ap:a∈P)
    (pos:roomPosition W P a patch side b x)(e:adjacent x y)
    (mx:x∈W (!b))(my:y∈W (!b)){k:I}(kb:side k=b)(xk:x∈patch k):
    roomPosition W P a patch side (!b) y:=by
  have reached:Reach W P patch side k:=by
    rcases pos with p|⟨j,s,r,v,vp,q⟩
    · exact .start ⟨a,ap,x,xk,by simpa only [kb] using p⟩
    · exact .hop r (by simp only [s,kb,Bool.not_not])
        ⟨v,vp,x,xk,by simpa only [kb] using q⟩
  exact .inr ⟨k,by simpa only [Bool.not_not] using kb,reached,x,xk,(Walk.refl mx).tail e my⟩

theorem read_across_rooms {D P Q:Set Site}{V:Bool→Set Site}
    {patch:I→Set Site}{side:I→Bool}
    (initial:∀a∈D,∃b,a∈V b)
    (changeRoom:∀a∈P,∀z∈Q,∀b x y,Walk D a x → Walk D x z →
      x∈V b → adjacent x y → y∈D → y∉V b →
      x∈V (!b) ∧ y∈V (!b) ∧ ∃i,side i=b ∧ x∈patch i)
    (hit:across D P Q):read (fun b=>D∩V b) P Q patch side:=by
  obtain ⟨a,ap,z,zq,p⟩:=hit
  have step (x:Site)(path:Walk D a x):∃b,x∈V b ∧ roomPosition (fun c=>D∩V c) P a patch side b x:=by
    obtain ⟨ad,seg⟩:=path
    induction seg with
    | refl =>
      obtain ⟨b,hb⟩:=initial a ad
      exact ⟨b,hb,.inl (Walk.refl ⟨ad,hb⟩)⟩
    | @tail x y pref edge ih =>
      obtain ⟨b,xb,pos⟩:=ih
      by_cases same:y∈V b
      · exact ⟨b,same,append_position pos edge.1 ⟨edge.2,same⟩⟩
      have left:Walk D a x:=⟨ad,pref⟩
      obtain ⟨xn,yn,i,ib,xi⟩:=changeRoom a ap z zq b x y left (left.symm.trans p) xb edge.1 edge.2 same
      exact ⟨!b,yn,exit_position ap pos edge.1 ⟨left.target_mem,xn⟩ ⟨edge.2,yn⟩ ib xi⟩
  obtain ⟨b,_,h⟩:=step z p
  rcases h with q|⟨j,s,r,v,vp,q⟩
  · exact .inl ⟨b,a,ap,z,zq,q⟩
  · exact .inr ⟨j,r,v,vp,z,zq,by simpa only [s,Bool.not_not] using q⟩

#print axioms read_across_rooms
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
