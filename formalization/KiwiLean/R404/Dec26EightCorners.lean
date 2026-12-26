import KiwiLean.R404.Dec26SquareSeams
/-! Classify the only gates with a genuine inside/outside ambiguity.
The exceptional centres are the intersections of the finitely many
fixed chart-face lines with the transverse physical board walls.
Their number is independent of the total number of thin seam buckets.
No assumption of disjoint colours or of a smooth random boundary. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def clearLine (a b:ℤ)(H:ℕ):Prop:=a+H<b ∨ b<a-H

private theorem stays {i x s l u:ℤ}{r H:ℕ}(rs:r≤H)
    (lo:clearLine i l H)(hi:clearLine i u H)(lx:l≤x)(xu:x≤u)
    (rx:(x-i).natAbs≤r)(hs:(s-i).natAbs≤H):l≤s ∧ s≤u:=by
  constructor
  · rcases lo with h|h <;> omega
  rcases hi with h|h <;> omega

private theorem close_to_edge {j y t l u:ℤ}{r H:ℕ}
    (ly:l≤y)(yu:y≤u)(yr:(y-j).natAbs≤r)(th:(t-j).natAbs≤H)
    (out:¬(l≤t ∧ t≤u)):(y-l).natAbs≤r+H ∨ (y-u).natAbs≤r+H:=by
  by_cases low:t<l
  · left;omega
  right;omega

private theorem if_vertical (D:Rect)(c u v:Site)(r H:ℕ)(sc:r≤H)
    (lo:clearLine c.1 D.xlo H)(hi:clearLine c.1 D.xhi H)
    (inside:u∈D.sites)(out:v∉D.sites)(near:u∈boxAround c r)(near':v∈boxAround c H):
    u∈boxAround (c.1,D.ylo) (r+H) ∨ u∈boxAround (c.1,D.yhi) (r+H):=by
  obtain ⟨i,j⟩:=c
  obtain ⟨x,y⟩:=u
  obtain ⟨s,t⟩:=v
  change _≤x ∧ x≤_ ∧ _≤y ∧ y≤_ at inside
  change ¬(_≤s ∧ s≤_ ∧ _≤t ∧ t≤_) at out
  change max (x-i).natAbs (y-j).natAbs≤r at near
  change max (s-i).natAbs (t-j).natAbs≤H at near'
  change (max (x-i).natAbs (y-D.ylo).natAbs≤r+H) ∨ (max (x-i).natAbs (y-D.yhi).natAbs≤r+H)
  rcases max_le_iff.mp near with ⟨rx,ry⟩
  rcases max_le_iff.mp near' with ⟨sx,sy⟩
  obtain ⟨ls,su⟩:=stays sc lo hi inside.1 inside.2.1 rx sx
  have tout:¬(D.ylo≤t ∧ t≤D.yhi):=fun h=>out ⟨ls,su,h⟩
  rcases close_to_edge inside.2.2.1 inside.2.2.2 ry sy tout with a|b
  · exact Or.inl (max_le (by omega) a)
  exact Or.inr (max_le (by omega) b)

private theorem if_horizontal (D:Rect)(c u v:Site)(r H:ℕ)(sc:r≤H)
    (lo:clearLine c.2 D.ylo H)(hi:clearLine c.2 D.yhi H)
    (inside:u∈D.sites)(out:v∉D.sites)(near:u∈boxAround c r)(near':v∈boxAround c H):
    u∈boxAround (D.xlo,c.2) (r+H) ∨ u∈boxAround (D.xhi,c.2) (r+H):=by
  obtain ⟨i,j⟩:=c
  obtain ⟨x,y⟩:=u
  obtain ⟨s,t⟩:=v
  change _≤x ∧ x≤_ ∧ _≤y ∧ y≤_ at inside
  change ¬(_≤s ∧ s≤_ ∧ _≤t ∧ t≤_) at out
  change max (x-i).natAbs (y-j).natAbs≤r at near
  change max (s-i).natAbs (t-j).natAbs≤H at near'
  change (max (x-D.xlo).natAbs (y-j).natAbs≤r+H) ∨ (max (x-D.xhi).natAbs (y-j).natAbs≤r+H)
  rcases max_le_iff.mp near with ⟨rx,ry⟩
  rcases max_le_iff.mp near' with ⟨sx,sy⟩
  obtain ⟨lt,tu⟩:=stays sc lo hi inside.2.2.1 inside.2.2.2 ry sy
  have sout:¬(D.xlo≤s ∧ s≤D.xhi):=fun h=>out ⟨h.1,h.2,lt,tu⟩
  rcases close_to_edge inside.1 inside.2.1 rx sx sout with a|b
  · exact Or.inl (max_le a (by omega))
  exact Or.inr (max_le b (by omega))

abbrev CornerIndex:=Bool×Bool×Bool
def crossPoint (D:Rect)(a:Site)(d:ℕ)(i:CornerIndex):Site:=
  if i.1 then (rail D.xlo D.xhi i.2.2,rail (a.2-2*d) (a.2+2*d) i.2.1)
  else (rail (a.1-2*d) (a.1+2*d) i.2.1,rail D.ylo D.yhi i.2.2)

def Transverse (D:Rect)(a:Site)(d H:ℕ):Prop:=
  (∀b,clearLine (rail (a.1-2*d) (a.1+2*d) b) D.xlo H ∧
       clearLine (rail (a.1-2*d) (a.1+2*d) b) D.xhi H) ∧
  (∀b,clearLine (rail (a.2-2*d) (a.2+2*d) b) D.ylo H ∧
       clearLine (rail (a.2-2*d) (a.2+2*d) b) D.yhi H)

/-- After the eight corner disks per chart have been charged, every
true retained on-board contact uses a gate whose entire H-cap is inside
the board. Every other gate can be declared purely wired exterior. -/
theorem inside_or_one_of_eight (D:Rect)(a u:Site){N d r H:ℕ}(s:Gate N)(sc:r≤H)
    (lines:Transverse D a d H)(inside:u∈D.sites)(near:u∈boxAround (center4 a d r s) r):
    boxAround (center4 a d r s) H⊆D.sites ∨
    ∃i:CornerIndex,u∈boxAround (crossPoint D a d i) (r+H):=by
  by_cases cap:boxAround (center4 a d r s) H⊆D.sites
  · exact Or.inl cap
  right
  obtain ⟨v,vb,vo⟩:=not_subset.mp cap
  obtain ⟨dir,side,k⟩:=s
  cases dir
  · have off:=lines.1 side
    rcases if_vertical D _ u v r H sc off.1 off.2 inside vo near vb with low|high
    · exact ⟨(false,side,true),low⟩
    exact ⟨(false,side,false),high⟩
  have off:=lines.2 side
  rcases if_horizontal D _ u v r H sc off.1 off.2 inside vo near vb with low|high
  · exact ⟨(true,side,true),low⟩
  exact ⟨(true,side,false),high⟩

#print axioms inside_or_one_of_eight
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

