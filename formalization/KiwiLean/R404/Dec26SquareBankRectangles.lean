import KiwiLean.R404.Dec26SquareAtlas
/-! An atlas port is not a family of a mesh-dependent number of lattice
boundary vertices: even in a corner bucket its set is exactly a union
of at most FOUR closed, axis-aligned (possibly empty or point) RECTANGLES.
Hence a positive atlas leg requires at most sixteen ordinary positive
segment-to-segment path bits on the same board. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def meetRects (A B:Rect):Rect:=⟨max A.xlo B.xlo,min A.xhi B.xhi,max A.ylo B.ylo,min A.yhi B.yhi⟩
theorem meetRects_sites (A B:Rect):(meetRects A B).sites=A.sites∩B.sites:=by
  ext ⟨u,v⟩
  simp only [meetRects,Rect.sites,mem_ofPred_eq,mem_inter_iff,max_le_iff,le_min_iff]
  tauto

def wallSegment (c:Site)(w:ℕ)(i:Bool×Bool):Rect:=
  if i.1 then let y:=if i.2 then c.2+w else c.2-w; ⟨c.1-w,c.1+w,y,y⟩
  else let x:=if i.2 then c.1+w else c.1-w; ⟨x,x,c.2-w,c.2+w⟩

theorem sphere_is_four (c z:Site)(w:ℕ):
    latticeDist c z=w ↔ ∃i:Bool×Bool,z∈(wallSegment c w i).sites:=by
  change max (z.1-c.1).natAbs (z.2-c.2).natAbs=w ↔ _
  constructor
  · intro h
    have side:z.1=c.1-w ∨ z.1=c.1+w ∨ z.2=c.2-w ∨ z.2=c.2+w:=by omega
    rcases side with a|a|a|a
    · refine ⟨(false,false),?_⟩
      change c.1-w≤z.1 ∧ z.1≤c.1-w ∧ c.2-w≤z.2 ∧ z.2≤c.2+w
      omega
    · refine ⟨(false,true),?_⟩
      change c.1+w≤z.1 ∧ z.1≤c.1+w ∧ c.2-w≤z.2 ∧ z.2≤c.2+w
      omega
    · refine ⟨(true,false),?_⟩
      change c.1-w≤z.1 ∧ z.1≤c.1+w ∧ c.2-w≤z.2 ∧ z.2≤c.2-w
      omega
    refine ⟨(true,true),?_⟩
    change c.1-w≤z.1 ∧ z.1≤c.1+w ∧ c.2+w≤z.2 ∧ z.2≤c.2+w
    omega
  rintro ⟨⟨ax,s⟩,h⟩
  cases ax <;> cases s
  · change c.1-w≤z.1 ∧ z.1≤c.1-w ∧ c.2-w≤z.2 ∧ z.2≤c.2+w at h
    omega
  · change c.1+w≤z.1 ∧ z.1≤c.1+w ∧ c.2-w≤z.2 ∧ z.2≤c.2+w at h
    omega
  · change c.1-w≤z.1 ∧ z.1≤c.1+w ∧ c.2-w≤z.2 ∧ z.2≤c.2-w at h
    omega
  change c.1-w≤z.1 ∧ z.1≤c.1+w ∧ c.2+w≤z.2 ∧ z.2≤c.2+w at h
  omega

def bankPiece {ρ:Type*}{N:ℕ}(c:ρ→Site)(d r:ℕ)(i:Port ρ N)(k:Bool×Bool):Rect:=
  meetRects (wallSegment (c i.1) (2*d) k)
    (meetRects (Rect.box (c i.2.1) d) (Rect.box (vertexCenter c d r i) r))

theorem bank_is_four {ρ:Type*}{N:ℕ}(c:ρ→Site)(d r:ℕ)(i:Port ρ N)(z:Site):
    z∈bank c d r i ↔ ∃k:Bool×Bool,z∈(bankPiece c d r i k).sites:=by
  change (latticeDist _ _=2*d ∧ _ ∧ _)↔_
  simp only [sphere_is_four,bankPiece,meetRects_sites,mem_inter_iff,Rect.box_sites]
  constructor
  · rintro ⟨⟨j,hj⟩,a,b⟩;exact ⟨j,hj,a,b⟩
  rintro ⟨j,hj,a,b⟩;exact ⟨⟨j,hj⟩,a,b⟩

theorem leg_is_sixteen {ρ:Type*}{N:ℕ}(c:ρ→Site)(d r:ℕ)(i j:Port ρ N)(S:Set Site):
    across S (bank c d r i) (bank c d r j) ↔ ∃l t:Bool×Bool,
      across S (bankPiece c d r i l).sites (bankPiece c d r j t).sites:=by
  constructor
  · rintro ⟨u,ui,v,vj,path⟩
    obtain ⟨l,ml⟩:=(bank_is_four c d r i u).mp ui
    obtain ⟨t,mt⟩:=(bank_is_four c d r j v).mp vj
    exact ⟨l,t,u,ml,v,mt,path⟩
  rintro ⟨l,t,u,hu,v,hv,path⟩
  exact ⟨u,(bank_is_four c d r i u).mpr ⟨l,hu⟩,v,(bank_is_four c d r j v).mpr ⟨t,hv⟩,path⟩

#print axioms leg_is_sixteen
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
