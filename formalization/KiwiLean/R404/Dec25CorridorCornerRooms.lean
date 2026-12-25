import KiwiLean.R404.Dec25CorridorSlitRectangles

/-! A sufficiently small leaf may contain a genuine obstacle vertex; it
need not be discarded. For separated square holes it meets at most one.
The complement of that hole is exactly the union of a vertical and a
horizontal rectangle, with a common kernel whenever both are present. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set

def keepInterval (l u a b:ℤ) : ℤ×ℤ :=
  if l<a then (l,min u (a-1)) else (max l (b+1),u)

theorem mem_keepInterval (l u a b z:ℤ) (small:u-l≤b-a) :
    (keepInterval l u a b).1≤z ∧ z≤(keepInterval l u a b).2 ↔ l≤z ∧ z≤u ∧ ¬(a≤z ∧ z≤b) := by
  by_cases low:l<a
  · simp only [keepInterval,ite_eq_left low,le_min_iff];omega
  · simp only [keepInterval,ite_eq_right low,max_le_iff];omega

def Rect.verticalPart (D H:Rect) : Rect :=
  let v:=keepInterval D.xlo D.xhi H.xlo H.xhi
  {D with xlo:=v.1,xhi:=v.2}

def Rect.horizontalPart (D H:Rect) : Rect :=
  let v:=keepInterval D.ylo D.yhi H.ylo H.yhi
  {D with ylo:=v.1,yhi:=v.2}

theorem corner_two_rectangles (D H:Rect)(small:D.smallFor H) :
    D.sites \ H.sites = (D.verticalPart H).sites ∪ (D.horizontalPart H).sites := by
  ext z
  have x:= mem_keepInterval _ _ _ _ z.1 small.1
  have y:= mem_keepInterval _ _ _ _ z.2 small.2
  constructor
  · rintro ⟨⟨xl,xh,yl,yh⟩,outside⟩
    by_cases h : H.xlo≤z.1 ∧ z.1≤H.xhi
    · have h' : ¬(H.ylo≤z.2 ∧ z.2≤H.yhi) := fun v=>outside ⟨h.1,h.2,v.1,v.2⟩
      exact .inr ⟨xl,xh,y.mpr ⟨yl,yh,h'⟩⟩
    · exact .inl ⟨(x.mpr ⟨xl,xh,h⟩).1,(x.mpr ⟨xl,xh,h⟩).2,yl,yh⟩
  · rintro (⟨xl,xh,yl,yh⟩|⟨xl,xh,yl,yh⟩)
    · obtain ⟨a,b,c⟩ := x.mp ⟨xl,xh⟩
      exact ⟨⟨a,b,yl,yh⟩, fun v=>c ⟨v.1,v.2.1⟩⟩
    · obtain ⟨a,b,c⟩ := y.mp ⟨yl,yh⟩
      exact ⟨⟨xl,xh,a,b⟩, fun v=>c v.2.2⟩

theorem corner_common_kernel (D H:Rect)(small:D.smallFor H)
    (vertical:(D.verticalPart H).sites.Nonempty)(horizontal:(D.horizontalPart H).sites.Nonempty) :
    ((D.verticalPart H).sites ∩ (D.horizontalPart H).sites).Nonempty := by
  obtain ⟨x,xa,xb,_,_⟩:=vertical
  obtain ⟨y,_,_,ya,yb⟩:=horizontal
  have gx:=(mem_keepInterval _ _ _ _ _ small.1).mp ⟨xa,xb⟩
  have gy:=(mem_keepInterval _ _ _ _ _ small.2).mp ⟨ya,yb⟩
  exact ⟨(x.1,y.2),⟨xa,xb,gy.1,gy.2.1⟩,gx.1,gx.2.1,ya,yb⟩

theorem Rect.diam_le (D:Rect) (w:ℕ) (xw:D.xhi-D.xlo≤w)(yw:D.yhi-D.ylo≤w)
    {z v:Site}(zD:z∈D.sites)(vD:v∈D.sites) : latticeDist z v≤w := by
  obtain ⟨a,b,c,d⟩:=zD;obtain ⟨e,f,g,h⟩:=vD
  change max (v.1-z.1).natAbs (v.2-z.2).natAbs≤w
  apply max_le <;> omega

theorem leaf_meets_one_square (D:Rect) (A:Finset Site) (s w:ℕ)
    (xw:D.xhi-D.xlo≤w)(yw:D.yhi-D.ylo≤w)
    (sep:∀i∈A,∀j∈A,i≠j → s+w+s < latticeDist i j) :
    D.sites \ (⋃i∈A,boxAround i s) = D.sites ∨
    ∃i∈A,D.sites \ (⋃i∈A,boxAround i s) = D.sites \ boxAround i s := by
  by_cases yes:∃i∈A,∃x∈D.sites,x∈boxAround i s
  · obtain ⟨i,ii,x,xD,xi⟩:=yes
    refine .inr ⟨i,ii,?_⟩
    ext z
    constructor
    · rintro ⟨zd,w⟩
      exact ⟨zd,fun q=>w (mem_iUnion₂.mpr ⟨i,ii,q⟩)⟩
    · rintro ⟨zd,qi⟩
      refine ⟨zd,?_⟩
      intro cv
      obtain ⟨j,jj,hit⟩:=mem_iUnion₂.mp cv
      by_cases eq:i=j
      · exact qi (eq.symm ▸ hit)
      have price:=sep i ii j jj eq
      have a:=latticeDist_triangle i x z
      have b:=latticeDist_triangle i z j
      have g:=D.diam_le w xw yw xD zd
      have u:latticeDist i x≤s:=xi
      have v:latticeDist j z≤s:=hit
      rw [latticeDist_comm z j] at b
      omega
  · left
    ext z
    constructor
    · exact fun h=>h.1
    · intro hz
      exact ⟨hz,fun v=>by obtain ⟨i,ii,hi⟩:=mem_iUnion₂.mp v;exact yes ⟨i,ii,z,hz,hi⟩⟩

#print axioms corner_two_rectangles
#print axioms corner_common_kernel
#print axioms leaf_meets_one_square
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
