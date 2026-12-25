import KiwiLean.R404.Dec25CorridorElbowGeometry

/-! Buffered switching on the overlap of a three-quadrant room. Exit rails
are deliberately INSIDE the overlap, not on the original straight walls:
an original terminal may itself stop precisely on a wall. Everything lost
when moving the rail is confined to a single reflex-vertex box, even for
the two lattice orientations having a diagonal edge across that corner. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set

def axisDepth (d:Bool)(c x:ℤ):ℤ:=if d then x-(c+1) else c-x
def elbowVertex (c:Site)(q:Quadrant):Site:=(exitLevel q.1 c.1,exitLevel q.2 c.2)
def elbowDepth (c:Site)(q:Quadrant)(b:Bool)(x:Site):ℤ:=
  if b then axisDepth q.2 c.2 x.2 else axisDepth q.1 c.1 x.1
def latchRoom (c:Site)(q:Quadrant)(s:ℕ)(b:Bool):Set Site:=
  {x|0≤elbowDepth c q b x ∧ ((s:ℤ)≤elbowDepth c q b x ∨ elbowDepth c q (!b) x<(s:ℤ))}

theorem depth_half (c:Site)(q:Quadrant)(b:Bool)(x:Site):
    x∈elbowRoom c q b ↔ 0≤elbowDepth c q b x:=by
  rcases q with ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> simp [elbowDepth,axisDepth,elbowRoom,axialHalf]

theorem latch_cover {c x:Site}{q:Quadrant}{s:ℕ}(_sp:0<s)
    (position:x∈elbowRoom c q false∪elbowRoom c q true):∃b,x∈latchRoom c q s b:=by
  rcases position with a|b
  · have ap:=(depth_half ..).mp a
    by_cases h:x∈latchRoom c q s false
    · exact ⟨false,h⟩
    refine ⟨true,?_⟩
    simp only [latchRoom,mem_ofPred_eq,Bool.not_false,Bool.not_true] at h ⊢
    omega
  · have bp:=(depth_half ..).mp b
    by_cases h:x∈latchRoom c q s true
    · exact ⟨true,h⟩
    refine ⟨false,?_⟩
    simp only [latchRoom,mem_ofPred_eq,Bool.not_false,Bool.not_true] at h ⊢
    omega

private theorem depth_delta {c x y:Site}{q:Quadrant}{b:Bool}(edge:adjacent x y):
    elbowDepth c q b x≤elbowDepth c q b y+1 ∧ elbowDepth c q b y≤elbowDepth c q b x+1:=by
  have within:y∈boxAround x 1:=adjacent_latticeDist_le_one edge
  rw [boxAround_eq_prod] at within
  obtain ⟨⟨xl,xh⟩,yl,yh⟩:=within
  rcases q with ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> simp [elbowDepth,axisDepth] <;> omega

private theorem corner_of_bounded_depths {c x:Site}{q:Quadrant}{b:Bool}{s:ℕ}
    (a: -(s:ℤ)-1 ≤ elbowDepth c q b x ∧ elbowDepth c q b x≤(s:ℤ)+1)
    (o: -(s:ℤ)-1 ≤ elbowDepth c q (!b) x ∧ elbowDepth c q (!b) x≤(s:ℤ)+1):
    x∈boxAround (elbowVertex c q) (s+1):=by
  rw [boxAround_eq_prod]
  change ((elbowVertex c q).1-(((s+1:ℕ):ℤ))≤x.1 ∧ x.1≤(elbowVertex c q).1+(((s+1:ℕ):ℤ))) ∧
    (elbowVertex c q).2-(((s+1:ℕ):ℤ))≤x.2 ∧ x.2≤(elbowVertex c q).2+(((s+1:ℕ):ℤ))
  rcases q with ⟨u,v⟩
  cases b <;> cases u <;> cases v <;> simp [elbowVertex,exitLevel,elbowDepth,axisDepth] at a o ⊢ <;> omega

private theorem scalar_latch_exit {A B A' B':ℤ}{s:ℕ} (pos:0<s)
    (a:A≤A'+1 ∧ A'≤A+1)(b:B≤B'+1 ∧ B'≤B+1)
    (own:0≤A ∧ ((s:ℤ)≤A ∨ B<s))(exit:¬(0≤A' ∧ ((s:ℤ)≤A' ∨ B'<s)))
    (inside:0≤A' ∨ 0≤B'):
    (-(s:ℤ)-1≤A ∧ A≤(s:ℤ)+1) ∧ (-(s:ℤ)-1≤B ∧ B≤(s:ℤ)+1) ∨
    A=(s:ℤ) ∧ (s:ℤ)≤B ∧ (s:ℤ)≤B':=by omega

theorem latch_turn {c x y:Site}{q:Quadrant}{b:Bool}{s:ℕ}(sp:0<s)
    (own:x∈latchRoom c q s b)(exit:y∉latchRoom c q s b)(edge:adjacent x y)
    (inside:y∈elbowRoom c q false∪elbowRoom c q true):
    x∈boxAround (elbowVertex c q) (s+1) ∨
    (elbowDepth c q b x=(s:ℤ) ∧ (s:ℤ)≤elbowDepth c q (!b) x ∧
     x∈latchRoom c q s (!b) ∧ y∈latchRoom c q s (!b)):=by
  have iy:0≤elbowDepth c q b y ∨ 0≤elbowDepth c q (!b) y:=by
    rcases inside with l|r
    · have h:=(depth_half ..).mp l
      cases b <;> simp [h]
    · have h:=(depth_half ..).mp r
      cases b <;> simp [h]
  rcases scalar_latch_exit sp (depth_delta (c:=c) (q:=q) (b:=b) edge)
     (depth_delta (c:=c) (q:=q) (b:=!b) edge) own exit iy with h|⟨atRail,far,far'⟩
  · exact .inl (corner_of_bounded_depths h.1 h.2)
  · exact .inr ⟨atRail,far,⟨(Int.natCast_nonneg s).trans far,.inl far⟩,
                ⟨(Int.natCast_nonneg s).trans far',.inl far'⟩⟩

#print axioms latch_cover
#print axioms latch_turn
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam


