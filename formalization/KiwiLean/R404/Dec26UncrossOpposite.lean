import KiwiLean.R404.Dec23PerpendicularRecords
import KiwiLean.R404.TriangularContourBoxes

/-! Exact uncrossing on the original six-neighbour triangular lattice.
Two paths having reversed order on opposite vertical sides can be
joined inside the original board. Auxiliary columns are used solely
outside it; none of their vertices can be mistaken for an intersection. -/
namespace KiwiLean.R404.Triangular.Drive.BankMeet
open Set
open scoped Classical
noncomputable section

private theorem next_x (a b y:ℤ)(step:b=a+1):adjacent (a,y) (b,y):=by
  refine Or.inl ⟨?_,rfl⟩
  change |b-a|=1
  rw [show b-a=1 by omega,abs_one]

theorem interlaced_walks_meet {a b l h s t u v:ℤ} {G J:Set Site}
    (wide:a<b)(tall:l<h)(sub:G ⊆ latticeAxisRectangle a b l h)(subJ:J ⊆ latticeAxisRectangle a b l h)
    (first:Walk G (a,s) (b,t)) (second:Walk J (a,u) (b,v))
    (west:s<u) (east:v<t) : ∃ z, Walk G (a,s) z ∧ Walk J (a,u) z := by
  let W:=latticeAxisRectangle (a-1) (b+1) l h
  let A:Set Site:={z | Walk G (a,s) z ∨ z.1=a-1 ∧ z.2 ≤ s ∨ z.1=b+1 ∧ t ≤ z.2}
  let B:Set Site:={z | Walk J (a,u) z ∨ z=(a-1,u) ∨ z=(b+1,v)}
  have out {z:Site}(mem:z∈latticeAxisRectangle a b l h):z∈W:=by
    obtain ⟨xl,xh,yl,yh⟩:=mem
    exact ⟨by omega,by omega,yl,yh⟩
  have st:l ≤ s ∧ s ≤ h:=(sub first.1).2.2
  have tt:l ≤ t ∧ t ≤ h:=(sub first.target_mem).2.2
  have ut:l ≤ u ∧ u ≤ h:=(subJ second.1).2.2
  have vt:l ≤ v ∧ v ≤ h:=(subJ second.target_mem).2.2
  have HA {z:Site}(p:Walk G (a,s) z):z∈A∩W:=⟨Or.inl p,out (sub p.target_mem)⟩
  have HB {z:Site}(p:Walk J (a,u) z):z∈B∩W:=⟨Or.inl p,out (subJ p.target_mem)⟩
  have left (i:ℤ)(p:l ≤ i)(q:i ≤ s):(a-1,i)∈A∩W:=
    ⟨Or.inr (Or.inl ⟨rfl,q⟩),le_rfl,by omega,p,q.trans st.2⟩
  have right (i:ℤ)(p:t ≤ i)(q:i ≤ h):(b+1,i)∈A∩W:=
    ⟨Or.inr (Or.inr ⟨rfl,p⟩),by omega,le_rfl,tt.1.trans p,q⟩
  have leftleg:Walk (A∩W) (a-1,l) (a-1,s):=by
    apply (walk_integer_column (T:={a-1}) (l:=l) (u:=s) (mem_singleton _)
      (left_mem_Icc.mpr st.1) (right_mem_Icc.mpr st.1)).mono
    rintro ⟨x,y⟩ ⟨hx,hy,hy'⟩
    change x=a-1 at hx
    subst x
    exact left _ hy hy'
  have rightleg:Walk (A∩W) (b+1,t) (b+1,h):=by
    apply (walk_integer_column (T:={b+1}) (l:=t) (u:=h) (mem_singleton _)
      (left_mem_Icc.mpr tt.2) (right_mem_Icc.mpr tt.2)).mono
    rintro ⟨x,y⟩ ⟨hx,hy,hy'⟩
    change x=b+1 at hx
    subst x
    exact right _ hy hy'
  have p:Walk (A∩W) (a,s) (b,t):=
    (first.restrict_of_component (V:={z|Walk G (a,s) z}) fun _ eq=>eq).mono fun _ hz=>HA hz.2
  have q:Walk (B∩W) (a,u) (b,v):=
    (second.restrict_of_component (V:={z|Walk J (a,u) z}) fun _ eq=>eq).mono fun _ hz=>HB hz.2
  have bot:=leftleg.tail (next_x _ _ _ (by omega)) (HA (Walk.refl first.1))
  have top:Walk (A∩W) (a-1,l) (b+1,h):=
    ((bot.trans p).tail (next_x _ _ _ rfl) (right _ le_rfl tt.2)).trans rightleg
  have init: (a-1,u)∈B∩W :=
    ⟨Or.inr (Or.inl rfl),le_rfl,by omega,ut.1,ut.2⟩
  have endp: (b+1,v)∈B∩W :=
    ⟨Or.inr (Or.inr rfl),by omega,le_rfl,vt.1,vt.2⟩
  have hor:Walk (B∩W) (a-1,u) (b+1,v):=
    (((Walk.refl init).tail (next_x _ _ _ (by omega)) (HB (Walk.refl second.1))).trans q).tail
      (next_x _ _ _ rfl) endp
  obtain ⟨z,zb,za⟩:=recordRectangleCrossingsIntersect (a-1) (b+1) l h B A _ _ _ _
    (by omega) tall rfl rfl rfl rfl hor top
  have ha:z∈A:=za.target_mem.1
  have hb:z∈B:=zb.target_mem.1
  rcases ha with meetA|⟨x,y⟩|⟨x,y⟩
  · rcases hb with meetB|rfl|rfl
    · exact ⟨z,meetA,meetB⟩
    · have bad:a ≤ a-1:=(sub meetA.target_mem).1
      omega
    · have bad:b+1 ≤ b:=(sub meetA.target_mem).2.1
      omega
  · rcases hb with meetB|rfl|rfl
    · have bad:a ≤ z.1:=(subJ meetB.target_mem).1
      omega
    · change u ≤ s at y
      omega
    · change b+1=a-1 at x
      omega
  rcases hb with meetB|rfl|rfl
  · have bad:z.1 ≤ b:=(subJ meetB.target_mem).2.1
    omega
  · change a-1=b+1 at x
    omega
  change t ≤ v at y
  omega

theorem interlaced_weak_meet {a b l h s t u v:ℤ} {G J:Set Site}
    (wide:a<b)(tall:l<h)(sub:G ⊆ latticeAxisRectangle a b l h)
    (subJ:J ⊆ latticeAxisRectangle a b l h)
    (first:Walk G (a,s) (b,t)) (second:Walk J (a,u) (b,v))
    (west:s ≤ u) (east:v ≤ t) : ∃z,Walk G (a,s) z ∧ Walk J (a,u) z := by
  rcases west.eq_or_lt with rfl|w
  · exact ⟨_,Walk.refl first.1,Walk.refl second.1⟩
  rcases east.eq_or_lt with rfl|e
  · exact ⟨_,first,second⟩
  exact interlaced_walks_meet wide tall sub subJ first second w e

theorem opposite_order_join {a b l h s t u v:ℤ} {G:Set Site}
    (wide:a<b)(tall:l<h)(sub:G ⊆ latticeAxisRectangle a b l h)
    (first:Walk G (a,s) (b,t)) (second:Walk G (a,u) (b,v))
    (west:s<u) (east:v<t) : Walk G (a,s) (b,v) := by
  obtain ⟨_,A,B⟩:=interlaced_walks_meet wide tall sub sub first second west east
  exact A.trans (B.symm.trans second)

#print axioms interlaced_walks_meet
#print axioms interlaced_weak_meet
#print axioms opposite_order_join
end
end KiwiLean.R404.Triangular.Drive.BankMeet
